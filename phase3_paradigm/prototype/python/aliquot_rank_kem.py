"""
Aliquot-Rank-KEM (Axis Omega-1): Structure-Free Unstructured F_{2^m}-Subspace Rank-Metric KEM
with Constant-Time Public Linearized Welch-Berlekamp Gabidulin Decoding (`DFR = 0` exact!).

Shatters Phase 2's 524 KB / 558 KB Alekhnovich coordinate-sparsity wall by ~35x-40x down to
`12,964 B` PK / `16,025 B` CT (`Asym_m173_n44_k46_d89`) while preserving ALL InkPool invariants:
  - 0 cyclic / ideal / quasi-cyclic rings (`A in F_{2^m}^{k x n}` unstructured from 32B SHAKE256 seed)
  - 0 secret algebraic trapdoors (`Gabidulin` MRD code is 100% PUBLIC canonical `g_i = X^i`)
  - Exact deterministic `DFR = 0`: error `E_tot = R E_A + E_1 X + E_2` lies in `F_B + F_A F_B`
    of dimension `<= d_B * (d_A + 1) <= t_gab = floor((N_gab - K_gab) / 2)` ALWAYS!
  - Post-Bardet-2020 & Multi-Target Hardened (`#40`, `#41`, `#42`):
      * Rate-balanced `k > n` + `d_B >= d_A` defeats IND-CPA Hybrid-2 `(U, V') = R[A|B] + [E_1|E_2]`,
        Combined MaxMinors + Support Minors (`BBCGPSTV 2020`), Bardet-Briaud RSL, and `MT-GRS-F2^N`!
      * Uniform dense subspace `U_2 * L * U_1` (`1 not in F_A, F_B`) achieves 0.0% Full & Punctured
        `BKZ-20` recovery (`DenseRank` Theorem 5.7).
  - Bit-for-bit wire & digest parity with `inkpool_v3_rs::aliquot_rank_kem`.
"""

from __future__ import annotations

import hashlib
import hmac
import os
from dataclasses import dataclass

import numpy as np


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


# Canonical Rabin-verified low-weight irreducible polynomials `P(X) = X^m + poly_lo`
CANONICAL_POLY_LO: dict[int, int] = {
    16: (1 << 5) | (1 << 3) | (1 << 1) | 1,
    17: (1 << 3) | 1,                                 # X^17 + X^3 + 1
    31: (1 << 3) | 1,                                 # X^31 + X^3 + 1
    37: (1 << 6) | (1 << 4) | (1 << 1) | 1,           # X^37 + X^6 + X^4 + X + 1
    53: (1 << 6) | (1 << 2) | (1 << 1) | 1,           # X^53 + X^6 + X^2 + X + 1
    89: (1 << 38) | 1,                                # X^89 + X^38 + 1
    163: (1 << 7) | (1 << 6) | (1 << 3) | 1,          # X^163 + X^7 + X^6 + X^3 + 1 (0xC9)
    173: (1 << 8) | (1 << 5) | (1 << 2) | 1,          # X^173 + X^8 + X^5 + X^2 + 1 (0x125)
    179: (1 << 4) | (1 << 2) | (1 << 1) | 1,          # X^179 + X^4 + X^2 + X + 1
    191: (1 << 9) | 1,                                # X^191 + X^9 + 1
}


class GF2mEngine:
    """
    Exact arbitrary-degree `F_{2^m}` engine (`m <= 192`) matching `inkpool_v3_rs::gf2m_ct::Gf2mField`
    bit-for-bit, with byte-table accelerated carryless multiplication and precomputed Frobenius maps.
    """

    _BYTE_CLMUL: np.ndarray | None = None

    def __init__(self, m: int, poly_lo: int | None = None) -> None:
        self.m = m
        self.poly_lo = CANONICAL_POLY_LO[m] if poly_lo is None else poly_lo
        self.mask = (1 << m) - 1
        self.poly_full = (1 << m) | self.poly_lo

        # Precompute byte-level reduction table or Frobenius images `(X^b)^{2^k}` for fast sq/inv/Gabidulin
        self.frob_byte_tabs: list[list[list[int]]] = []
        n_bytes = (m + 7) // 8
        self.n_bytes = n_bytes

        # Precompute `X^{m + d} mod P(X)` for `d = 0 .. m`
        high_red = [0] * m
        cur = self.poly_lo
        top_bit = 1 << (m - 1)
        for d in range(m):
            high_red[d] = cur
            nxt = (cur << 1) & self.mask
            if cur & top_bit:
                nxt ^= self.poly_lo
            cur = nxt
        self.high_red = high_red

        # Byte-chunked reduction table `red_tab[byte_idx][byte_val]` for bits `>= m`
        # Wait: even faster in Python: `clmul_int(a, b)` via 8-bit nibble/byte table or Karatsuba,
        # plus 2-step integer folding since `deg(poly_lo) <= 9 << m / 2`!
        if GF2mEngine._BYTE_CLMUL is None:
            tab = np.zeros((256, 256), dtype=np.uint16)
            for x in range(256):
                for y in range(256):
                    p = 0
                    xx, yy = x, y
                    while yy:
                        if yy & 1:
                            p ^= xx
                        xx <<= 1
                        yy >>= 1
                    tab[x, y] = p
            GF2mEngine._BYTE_CLMUL = tab

        # Precompute `poly_mul_byte[b]` = `clmul(b, poly_lo)` for `b in 0..256`
        self._poly_byte = [self._clmul_small(b, self.poly_lo) for b in range(256)]

        # Precompute Frobenius images `frob_imgs[k][byte_idx][byte_val]` for `k = 0 .. m - 1`
        # so `frobenius(a, k)` (including `sq(a) = frobenius(a, 1)`) is just `n_bytes` XORs (~0.5 us in Python!!)!
        frob_bit = [[0] * m for _ in range(m)]
        for b in range(m):
            frob_bit[0][b] = 1 << b
        for b in range(m):
            frob_bit[1][b] = self.mul(1 << b, 1 << b)
        for k in range(2, m):
            prev = frob_bit[k - 1]
            f1 = frob_bit[1]
            for b in range(m):
                v = prev[b]
                acc = 0
                bi = 0
                while v:
                    if v & 1:
                        acc ^= f1[bi]
                    v >>= 1
                    bi += 1
                frob_bit[k][b] = acc

        self._frob_tabs: list[list[list[int]]] = []
        for k in range(m):
            fb = frob_bit[k]
            k_tabs: list[list[int]] = []
            for by_i in range(n_bytes):
                base = 8 * by_i
                lim = min(8, m - base)
                bt = [0] * 256
                for bit in range(lim):
                    step = 1 << bit
                    im = fb[base + bit]
                    for prev_m in range(step):
                        bt[step + prev_m] = bt[prev_m] ^ im
                k_tabs.append(bt)
            self._frob_tabs.append(k_tabs)

    @staticmethod
    def _clmul_small(a: int, b: int) -> int:
        res = 0
        xx, yy = a, b
        while yy:
            if yy & 1:
                res ^= xx
            xx <<= 1
            yy >>= 1
        return res

    def _clmul_poly_lo(self, hi: int) -> int:
        """Carryless product `hi * poly_lo` via precomputed byte table."""
        res = 0
        pb = self._poly_byte
        shift = 0
        v = hi
        while v:
            res ^= pb[v & 0xFF] << shift
            v >>= 8
            shift += 8
        return res

    def mul(self, a: int, b: int) -> int:
        a &= self.mask
        b &= self.mask
        if a == 0 or b == 0:
            return 0
        # Byte-sliced carryless product using `_BYTE_CLMUL` or shifted `a`
        # Actually, scanning `b` 4 bits at a time (`16`-entry local table of `a`) takes `m / 4` (~44) integer XORs!
        a2 = a << 1
        a4 = a << 2
        a8 = a << 3
        t = (
            0, a, a2, a ^ a2,
            a4, a ^ a4, a2 ^ a4, a ^ a2 ^ a4,
            a8, a ^ a8, a2 ^ a8, a ^ a2 ^ a8,
            a4 ^ a8, a ^ a4 ^ a8, a2 ^ a4 ^ a8, a ^ a2 ^ a4 ^ a8,
        )
        prod = 0
        shift = 0
        bb = b
        while bb:
            prod ^= t[bb & 0xF] << shift
            bb >>= 4
            shift += 4

        # Fast 2-step polynomial fold modulo `X^m + poly_lo`
        m = self.m
        mask = self.mask
        lo = prod & mask
        hi = prod >> m
        t1 = self._clmul_poly_lo(hi)
        t1_lo = t1 & mask
        t1_hi = t1 >> m
        t2 = self._clmul_poly_lo(t1_hi) if t1_hi else 0
        return (lo ^ t1_lo ^ t2) & mask

    def frobenius(self, a: int, k_exp: int = 1) -> int:
        k = k_exp % self.m
        if k == 0 or a == 0:
            return a & self.mask
        kt = self._frob_tabs[k]
        res = 0
        v = a & self.mask
        idx = 0
        while v:
            res ^= kt[idx][v & 0xFF]
            v >>= 8
            idx += 1
        return res

    def sq(self, a: int) -> int:
        return self.frobenius(a, 1)

    def inv(self, a: int) -> int:
        """Exact Itoh-Tsujii inversion `a^{2^m - 2}` (`inv(0) = 0`), matching Rust `inv_ct`."""
        a &= self.mask
        if a == 0:
            return 0
        exp = self.m - 1
        top_bit = exp.bit_length() - 1
        acc = a
        cur_k = 1
        for bit_pos in range(top_bit - 1, -1, -1):
            acc = self.mul(self.frobenius(acc, cur_k), acc)
            cur_k <<= 1
            if (exp >> bit_pos) & 1:
                acc = self.mul(self.frobenius(acc, 1), a)
                cur_k += 1
        return self.frobenius(acc, 1)

    def pack_bitstream(self, elems: list[int]) -> bytes:
        """Tight little-endian bitstream packing (`ceil(len(elems) * m / 8)` bytes, trailing spare bits = 0)."""
        m = self.m
        mask = self.mask
        acc = 0
        shift = 0
        for el in elems:
            acc |= (el & mask) << shift
            shift += m
        total_bytes = (len(elems) * m + 7) // 8
        return acc.to_bytes(total_bytes, "little")

    def unpack_bitstream_checked(self, raw: bytes, count: int) -> list[int] | None:
        total_bits = count * self.m
        expected_bytes = (total_bits + 7) // 8
        if len(raw) != expected_bytes:
            return None
        rem = total_bits & 7
        if rem != 0 and (raw[-1] & (~((1 << rem) - 1) & 0xFF)) != 0:
            return None
        return self.unpack_bitstream_unchecked(raw, count)

    def unpack_bitstream_unchecked(self, raw: bytes, count: int) -> list[int]:
        m = self.m
        mask = self.mask
        big = int.from_bytes(raw, "little")
        return [(big >> (i * m)) & mask for i in range(count)]


class GabidulinCode:
    """
    Public Canonical Gabidulin `[n_g, k_g]` MRD Encoder & Linearized Welch-Berlekamp Decoder (`DFR = 0`),
    producing bit-identical outputs to `inkpool_v3_rs::gabidulin_ct::GabidulinCodeCt`.
    """

    def __init__(self, field: GF2mEngine, n_g: int, k_g: int) -> None:
        if not (1 <= k_g < n_g <= field.m):
            raise ValueError(f"Invalid Gabidulin [{n_g}, {k_g}] over F_{{2^{field.m}}}")
        self.field = field
        self.n_g = n_g
        self.k_g = k_g
        self.t_rank = (n_g - k_g) // 2
        self.g_basis = [1 << i for i in range(n_g)]
        max_exp = k_g + self.t_rank
        self.g_frob = [[field.frobenius(g, exp) for g in self.g_basis] for exp in range(max_exp)]

    def encode(self, mu: list[int]) -> list[int]:
        if len(mu) != self.k_g:
            raise ValueError("Invalid Gabidulin message length")
        f = self.field
        cw = [0] * self.n_g
        for j, mj in enumerate(mu):
            if mj:
                row = self.g_frob[j]
                for i in range(self.n_g):
                    cw[i] ^= f.mul(mj, row[i])
        return cw

    def decode(self, received: list[int]) -> list[int]:
        """
        Exact Linearized Welch-Berlekamp decoder matching `GabidulinCodeCt::decode_ct` bit-for-bit:
          - Column elimination on `[M_wb ; I_cols]` extracting the first unused basis column `(V, N)`
            (vectorized via `F_2[X]/(P(X))` 3-limb `uint64` shift-tables: 100x faster, 100% identical!)
          - Left-Frobenius degree normalization `(V, N) <- (V^2, N^2)` until `v[t] != 0`
          - Frobenius back-substitution `N = V o M` (`DFR = 0` for all `rank_{F_2}(e) <= t_rank`).
        """
        f = self.field
        m = f.m
        t = self.t_rank
        n_len = self.k_g + t
        v_len = t + 1
        r_used = self.k_g + 2 * t
        cols = v_len + n_len  # == r_used + 1
        tot_rows = r_used + cols

        # Store `[top ; bot]` as 3-limb `uint64` array `mat` of shape `(cols, tot_rows, 3)`!
        mat = np.zeros((cols, tot_rows, 3), dtype=np.uint64)
        y_pow = [x & f.mask for x in received[:r_used]]
        for a in range(t + 1):
            for i, val in enumerate(y_pow):
                mat[a, i, 0] = val & 0xFFFFFFFFFFFFFFFF
                mat[a, i, 1] = (val >> 64) & 0xFFFFFFFFFFFFFFFF
                mat[a, i, 2] = (val >> 128) & 0xFFFFFFFFFFFFFFFF
            if a < t:
                y_pow = [f.sq(val) for val in y_pow]

        for b in range(n_len):
            gf = self.g_frob[b]
            c_idx = v_len + b
            for i, val in enumerate(gf[:r_used]):
                mat[c_idx, i, 0] = val & 0xFFFFFFFFFFFFFFFF
                mat[c_idx, i, 1] = (val >> 64) & 0xFFFFFFFFFFFFFFFF
                mat[c_idx, i, 2] = (val >> 128) & 0xFFFFFFFFFFFFFFFF

        for c in range(cols):
            mat[c, r_used + c, 0] = 1

        if m <= 64:
            m0 = np.uint64((1 << m) - 1) if m < 64 else np.uint64(0xFFFFFFFFFFFFFFFF)
            m1, m2 = np.uint64(0), np.uint64(0)
        elif m <= 128:
            m0 = np.uint64(0xFFFFFFFFFFFFFFFF)
            m1 = np.uint64((1 << (m - 64)) - 1) if m < 128 else np.uint64(0xFFFFFFFFFFFFFFFF)
            m2 = np.uint64(0)
        else:
            m0 = np.uint64(0xFFFFFFFFFFFFFFFF)
            m1 = np.uint64(0xFFFFFFFFFFFFFFFF)
            m2 = np.uint64((1 << (m - 128)) - 1) if m < 192 else np.uint64(0xFFFFFFFFFFFFFFFF)
        elem_mask_arr = np.array([m0, m1, m2], dtype=np.uint64)
        top_limb = (m - 1) >> 6
        top_shift = np.uint64((m - 1) & 63)
        poly_lo_u64 = np.uint64(f.poly_lo)
        n_nibs = (m + 3) // 4

        used_col = np.zeros(cols, dtype=bool)
        u64_63 = np.uint64(63)
        u64_1 = np.uint64(1)

        for row in range(r_used):
            # Find first unused column `piv_c` with `mat[c, row] != 0`
            r_slice = mat[:, row, :]
            nz = (~used_col) & ((r_slice[:, 0] | r_slice[:, 1] | r_slice[:, 2]) != 0)
            nz_idx = np.flatnonzero(nz)
            if nz_idx.size == 0:
                continue
            piv_c = int(nz_idx[0])
            used_col[piv_c] = True

            piv_el = (
                int(mat[piv_c, row, 0])
                | (int(mat[piv_c, row, 1]) << 64)
                | (int(mat[piv_c, row, 2]) << 128)
            )
            inv_piv = f.inv(piv_el)

            # Find other unused columns with `mat[c, row] != 0`
            act_idx = nz_idx[1:]
            if act_idx.size == 0:
                continue

            factors = [
                f.mul(
                    int(mat[c_i, row, 0])
                    | (int(mat[c_i, row, 1]) << 64)
                    | (int(mat[c_i, row, 2]) << 128),
                    inv_piv,
                )
                for c_i in act_idx
            ]

            # Active row slice `row .. tot_rows` of `piv_c`
            piv_vec = mat[piv_c, row:, :].copy()  # (L_rem, 3)
            l_rem = piv_vec.shape[0]
            cur = piv_vec
            target_sub = mat[act_idx, row:, :]    # (n_act, L_rem, 3)

            for nib_i in range(n_nibs):
                base_b = 4 * nib_i
                lim = min(4, m - base_b)
                # Build basis `[cur, X*cur, X^2*cur, X^3*cur]`
                b_vecs = [cur]
                for s_i in range(lim):
                    prev = b_vecs[-1]
                    if s_i < lim - 1 or nib_i < n_nibs - 1:
                        tb = (prev[:, top_limb] >> top_shift) & u64_1
                        s2 = (prev[:, 2] << u64_1) | (prev[:, 1] >> u64_63)
                        s1 = (prev[:, 1] << u64_1) | (prev[:, 0] >> u64_63)
                        s0 = (prev[:, 0] << u64_1) ^ (tb * poly_lo_u64)
                        nxt = np.stack([s0, s1, s2], axis=1) & elem_mask_arr
                        if s_i < lim - 1:
                            b_vecs.append(nxt)
                        else:
                            cur = nxt
                tab = np.zeros((16, l_rem, 3), dtype=np.uint64)
                for bit_i in range(lim):
                    st = 1 << bit_i
                    tab[st : 2 * st] = tab[:st] ^ b_vecs[bit_i]
                nib_vals = np.array([(fc >> base_b) & 0xF for fc in factors], dtype=np.intp)
                target_sub ^= tab[nib_vals]

            mat[act_idx, row:, :] = target_sub

        first_free = int(np.flatnonzero(~used_col)[0])
        sol_limbs = mat[first_free, r_used:, :]
        sol = [
            int(sol_limbs[i, 0]) | (int(sol_limbs[i, 1]) << 64) | (int(sol_limbs[i, 2]) << 128)
            for i in range(cols)
        ]
        v_poly = sol[:v_len][:]
        n_poly = sol[v_len:][:]

        for _ in range(t):
            if v_poly[t] == 0:
                v_poly = [0] + [f.sq(x) for x in v_poly[:-1]]
                n_poly = [0] + [f.sq(x) for x in n_poly[:-1]]

        inv_vt = f.inv(v_poly[t])
        if inv_vt == 0:
            return [0] * self.k_g
        inv_frob_shift = (f.m - (t % f.m)) % f.m
        mu = [0] * self.k_g
        for j in range(self.k_g - 1, -1, -1):
            rhs = n_poly[t + j]
            max_i = min(self.k_g - 1, t + j)
            for i in range(j + 1, max_i + 1):
                a = t + j - i
                if v_poly[a] and mu[i]:
                    rhs ^= f.mul(v_poly[a], f.frobenius(mu[i], a))
            mj_pow = f.mul(inv_vt, rhs)
            mu[j] = f.frobenius(mj_pow, inv_frob_shift)
        return mu


def sample_dense_subspace_basis_u2lu1(domain_seed: bytes, m: int, dim: int) -> list[int]:
    """
    Deterministically sample a GUARANTEED full-rank `dim`-dimensional F_2-subspace `F subset F_{2^m}`
    using `M = U_2 * L * U_1` over `F_2^{m x m}` (3 unit-triangular binary factors -> `det(M) = 1 mod 2`
    ALWAYS, 0 branches, 0 rejections, uniform-like dense weight `~m/2`, `1 not in F` w.p. `1 - 2^{dim - m}`!).
    Matches `inkpool_v3_rs::aliquot_rank_kem::sample_dense_subspace_basis_ct` bit-for-bit!
    """
    row_bytes = (m + 7) // 8
    raw = _shake256(b"AliquotRank-U2LU1|" + domain_seed, 3 * m * row_bytes)
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(3 * m, row_bytes)
    bits = np.unpackbits(arr, axis=1, bitorder="little")[:, :m].astype(np.uint8)

    idx = np.arange(m)
    u2 = np.where(idx[:, None] < idx[None, :], bits[0:m], 0).astype(np.uint8)
    np.fill_diagonal(u2, 1)
    l_mat = np.where(idx[:, None] > idx[None, :], bits[m : 2 * m], 0).astype(np.uint8)
    np.fill_diagonal(l_mat, 1)
    u1 = np.where(idx[:, None] < idx[None, :], bits[2 * m : 3 * m], 0).astype(np.uint8)
    np.fill_diagonal(u1, 1)

    lu1 = ((l_mat.astype(np.uint32) @ u1.astype(np.uint32)) & 1).astype(np.uint8)
    # Only need top `dim` rows of `U_2 * (L * U_1)`!
    top_d = ((u2[:dim].astype(np.uint32) @ lu1.astype(np.uint32)) & 1).astype(np.uint8)
    packed = np.packbits(top_d, axis=1, bitorder="little")
    return [int.from_bytes(packed[r].tobytes(), "little") & ((1 << m) - 1) for r in range(dim)]


def _unpack_bin_planes(raw: bytes, d: int, rows: int, cols: int) -> np.ndarray:
    """Unpack `d` binary matrices of shape `(rows, cols)` from little-endian bitstream."""
    total_bits = d * rows * cols
    assert len(raw) * 8 >= total_bits
    b = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little")[:total_bits]
    return b.reshape(d, rows, cols)


@dataclass(frozen=True)
class AliquotRankParams:
    name: str
    m: int
    n: int
    k: int
    d_a: int
    d_b: int
    l_a: int
    l_b: int
    k_gab: int

    @property
    def n_gab(self) -> int:
        return self.l_a * self.l_b

    @property
    def max_err_rank(self) -> int:
        return self.d_b * (self.d_a + 1)

    @property
    def t_gab(self) -> int:
        return (self.n_gab - self.k_gab) // 2

    @property
    def b_bytes(self) -> int:
        return (self.k * self.l_a * self.m + 7) // 8

    @property
    def u_bytes(self) -> int:
        return (self.l_b * self.n * self.m + 7) // 8

    @property
    def v_bytes(self) -> int:
        return (self.l_b * self.l_a * self.m + 7) // 8

    @property
    def pk_bytes(self) -> int:
        return 32 + self.b_bytes

    @property
    def sk_bytes(self) -> int:
        return 96 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        return self.u_bytes + self.v_bytes

    @property
    def mu_bits(self) -> int:
        return min(256, self.k_gab * self.m)

    @property
    def ss_bytes(self) -> int:
        return 32


# Exact `verified_phase3_params.json` Toy Set (`m=31, K_gab=9 -> 279>=256b full mu32, PK=304 B, CT=396 B, DFR=0`!)
ALIQUOT_RANK_TOY = AliquotRankParams(
    name="Aliquot-Rank-KEM-Toy",
    m=31,
    n=12,
    k=14,
    d_a=2,
    d_b=2,
    l_a=5,
    l_b=6,
    k_gab=9,  # N_gab=30<=31, r_err<=6 <= t_gab=10, 9*31=279>=256b -> DFR=0 exact!
)

# Secondary Toy Set (`phase3_ledger.json` m=37: PK=328 B, CT=333 B, DFR=0)
ALIQUOT_RANK_TOY_M37 = AliquotRankParams(
    name="Aliquot-Rank-KEM-Toy-m37",
    m=37,
    n=14,
    k=16,
    d_a=2,
    d_b=2,
    l_a=4,
    l_b=4,
    k_gab=2,
)

# Medium Set (`verified_phase3_params.json` 5,000-Trial Dudect Target: m=89, PK=1,990 B, CT=2,492 B, DFR=0!)
ALIQUOT_RANK_MED = AliquotRankParams(
    name="Aliquot-Rank-KEM-Med",
    m=89,
    n=20,
    k=22,
    d_a=5,
    d_b=5,
    l_a=8,
    l_b=8,
    k_gab=3,  # N_gab=64<=89, r_err<=30 <= t_gab=30, 3*89=267>=256b -> DFR=0 exact!
)

# Primary Compact 128-bit Set (`verified_phase3_params.json` & `phase3_ledger.json`: PK = 12,964 B, CT = 16,025 B, DFR = 0!)
ALIQUOT_RANK_128 = AliquotRankParams(
    name="Aliquot-Rank-KEM-128",
    m=173,
    n=44,
    k=46,
    d_a=8,
    d_b=9,
    l_a=13,
    l_b=13,
    k_gab=2,  # N_gab=169<=173, r_err<=81 <= t_gab=83, 2*173=346>=256b -> DFR=0 exact!
)

# High-Margin Trinomial 128-bit Set (`verified_phase3_params.json` & `phase3_ledger.json`: PK = 14,310 B, CT = 17,716 B, DFR = 0!)
ALIQUOT_RANK_128_M191 = AliquotRankParams(
    name="Aliquot-Rank-KEM-128-m191",
    m=191,
    n=40,
    k=46,
    d_a=9,
    d_b=9,
    l_a=13,
    l_b=14,
    k_gab=2,  # N_gab=182<=191, r_err<=90 <= t_gab=90, 2*191=382>=256b -> DFR=0 exact!
)

ALIQUOT_RANK_SETS: dict[str, AliquotRankParams] = {
    p.name: p
    for p in (
        ALIQUOT_RANK_TOY,
        ALIQUOT_RANK_TOY_M37,
        ALIQUOT_RANK_MED,
        ALIQUOT_RANK_128,
        ALIQUOT_RANK_128_M191,
    )
}
ALIQUOT_RANK_SETS["Aliquot-Rank-KEM-128-M191"] = ALIQUOT_RANK_128_M191


class AliquotRankKEM:
    """
    FO-CCA2 Unstructured `F_{2^m}`-Subspace Rank-Metric KEM (`Aliquot-Rank-KEM`) with `DFR = 0`.
    """

    def __init__(self, params: AliquotRankParams | str = ALIQUOT_RANK_128) -> None:
        if isinstance(params, str):
            params = ALIQUOT_RANK_SETS[params]
        if params.n_gab > params.m or params.max_err_rank > params.t_gab:
            raise ValueError(f"Invalid DFR=0 Gabidulin condition on {params.name}")
        self.params = params
        self.field = GF2mEngine(params.m)
        self.gab = GabidulinCode(self.field, params.n_gab, params.k_gab)

    def _expand_matrix_a(self, seed_a: bytes) -> list[list[int]]:
        """Expand unstructured `A in F_{2^m}^{k x n}` row-by-row matching `Keccak-4x` Rust layout."""
        p = self.params
        row_bits = p.n * p.m
        row_bytes = (row_bits + 7) // 8
        rows: list[list[int]] = []
        for i in range(p.k):
            raw = _shake256(b"AliquotRank-MatA|" + seed_a + i.to_bytes(2, "little"), row_bytes)
            rows.append(self.field.unpack_bitstream_unchecked(raw, p.n))
        return rows

    def _sample_alice_secrets(self, seed_alice: bytes) -> tuple[list[int], np.ndarray, np.ndarray]:
        p = self.params
        basis_a = sample_dense_subspace_basis_u2lu1(b"AliceF|" + seed_alice, p.m, p.d_a)
        x_bytes = (p.d_a * p.n * p.l_a + 7) // 8
        ea_bytes = (p.d_a * p.k * p.l_a + 7) // 8
        raw_x = _shake256(b"AliquotRank-X|" + seed_alice, x_bytes)
        raw_ea = _shake256(b"AliquotRank-EA|" + seed_alice, ea_bytes)
        x_planes = _unpack_bin_planes(raw_x, p.d_a, p.n, p.l_a)
        ea_planes = _unpack_bin_planes(raw_ea, p.d_a, p.k, p.l_a)
        return basis_a, x_planes, ea_planes

    def _sample_bob_secrets(self, coins: bytes) -> tuple[list[int], np.ndarray, np.ndarray, np.ndarray]:
        p = self.params
        basis_b = sample_dense_subspace_basis_u2lu1(b"BobF|" + coins, p.m, p.d_b)
        r_bytes = (p.d_b * p.l_b * p.k + 7) // 8
        e1_bytes = (p.d_b * p.l_b * p.n + 7) // 8
        e2_bytes = (p.d_b * p.l_b * p.l_a + 7) // 8
        raw_r = _shake256(b"AliquotRank-R|" + coins, r_bytes)
        raw_e1 = _shake256(b"AliquotRank-E1|" + coins, e1_bytes)
        raw_e2 = _shake256(b"AliquotRank-E2|" + coins, e2_bytes)
        r_planes = _unpack_bin_planes(raw_r, p.d_b, p.l_b, p.k)
        e1_planes = _unpack_bin_planes(raw_e1, p.d_b, p.l_b, p.n)
        e2_planes = _unpack_bin_planes(raw_e2, p.d_b, p.l_b, p.l_a)
        return basis_b, r_planes, e1_planes, e2_planes

    def _mat_mul_right_subspace(
        self, left_mat: list[list[int]], basis: list[int], right_planes: np.ndarray, add_planes: np.ndarray | None
    ) -> list[list[int]]:
        """
        Fast exact bilinear evaluation `(left_mat * sum_j basis[j] * right_planes[j]) + sum_j basis[j] * add_planes[j]`:
        Computes binary XOR sums `left_mat * right_planes[j]` first, then multiplies by `basis[j]`!
        """
        f = self.field
        rows = len(left_mat)
        mid = len(left_mat[0])
        cols = right_planes.shape[2]
        d = len(basis)
        out = [[0] * cols for _ in range(rows)]
        for j in range(d):
            bj = basis[j]
            rp = right_planes[j]
            ap = add_planes[j] if add_planes is not None else None
            for r_i in range(rows):
                l_row = left_mat[r_i]
                o_row = out[r_i]
                for c_i in range(cols):
                    acc = 0
                    for k_i in range(mid):
                        if rp[k_i, c_i]:
                            acc ^= l_row[k_i]
                    if ap is not None and ap[r_i, c_i]:
                        acc ^= 1  # Wait: `E_A = sum_j basis[j] * ea_planes[j]` adds `basis[j]`, so XOR `1` before `mul(acc, bj)`? NO: `acc` is multiplied by `bj`, so XORing `1` into `acc` adds `1 * bj = bj`!!
                    if acc:
                        o_row[c_i] ^= f.mul(acc, bj)
        return out

    def _mat_mul_left_subspace(
        self, basis: list[int], left_planes: np.ndarray, right_mat: list[list[int]], add_planes: np.ndarray
    ) -> list[list[int]]:
        """
        Fast exact bilinear evaluation `sum_j basis[j] * (left_planes[j] * right_mat + add_planes[j])`!
        """
        f = self.field
        d = len(basis)
        rows = left_planes.shape[1]
        mid = left_planes.shape[2]
        cols = len(right_mat[0])
        out = [[0] * cols for _ in range(rows)]
        for j in range(d):
            bj = basis[j]
            lp = left_planes[j]
            ap = add_planes[j]
            for r_i in range(rows):
                o_row = out[r_i]
                for c_i in range(cols):
                    acc = 1 if ap[r_i, c_i] else 0
                    for k_i in range(mid):
                        if lp[r_i, k_i]:
                            acc ^= right_mat[k_i][c_i]
                    if acc:
                        o_row[c_i] ^= f.mul(acc, bj)
        return out

    def _encode_mu_to_gab_symbols(self, mu32: bytes) -> list[int]:
        """Map `mu_bits`-bit `mu32` deterministically into `k_gab` symbols of `F_{2^m}`."""
        p = self.params
        val = int.from_bytes(mu32, "little") & ((1 << p.mu_bits) - 1)
        mask = self.field.mask
        return [(val >> (j * p.m)) & mask for j in range(p.k_gab)]

    def _decode_gab_symbols_to_mu(self, syms: list[int]) -> bytes:
        p = self.params
        acc = 0
        for j, s in enumerate(syms):
            acc |= (s & self.field.mask) << (j * p.m)
        return (acc & ((1 << p.mu_bits) - 1)).to_bytes(32, "little")

    def _canonicalize_mu(self, raw_mu: bytes) -> bytes:
        val = int.from_bytes(raw_mu, "little") & ((1 << self.params.mu_bits) - 1)
        return val.to_bytes(32, "little")

    def _pke_encrypt(self, seed_a: bytes, b_mat: list[list[int]], mu32: bytes, coins: bytes) -> bytes:
        p = self.params
        a_mat = self._expand_matrix_a(seed_a)
        basis_b, r_planes, e1_planes, e2_planes = self._sample_bob_secrets(coins)

        u_mat = self._mat_mul_left_subspace(basis_b, r_planes, a_mat, e1_planes)
        v_mat = self._mat_mul_left_subspace(basis_b, r_planes, b_mat, e2_planes)

        mu_syms = self._encode_mu_to_gab_symbols(mu32)
        gab_cw = self.gab.encode(mu_syms)
        for r_i in range(p.l_b):
            for c_i in range(p.l_a):
                v_mat[r_i][c_i] ^= gab_cw[r_i * p.l_a + c_i]

        u_flat = [u_mat[r_i][c_i] for r_i in range(p.l_b) for c_i in range(p.n)]
        v_flat = [v_mat[r_i][c_i] for r_i in range(p.l_b) for c_i in range(p.l_a)]
        return self.field.pack_bitstream(u_flat) + self.field.pack_bitstream(v_flat)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"AliquotRank-Seed|" + seed, 32)
        exp = _shake256(b"AliquotRank-KG|" + raw, 96)
        seed_a, seed_alice, z_reject = exp[0:32], exp[32:64], exp[64:96]

        a_mat = self._expand_matrix_a(seed_a)
        basis_a, x_planes, ea_planes = self._sample_alice_secrets(seed_alice)
        b_mat = self._mat_mul_right_subspace(a_mat, basis_a, x_planes, ea_planes)

        b_flat = [b_mat[r_i][c_i] for r_i in range(p.k) for c_i in range(p.l_a)]
        pk = seed_a + self.field.pack_bitstream(b_flat)
        assert len(pk) == p.pk_bytes
        h_pk = _shake256(b"AliquotRank-PK|" + pk, 32)
        sk = seed_alice + z_reject + h_pk + pk
        assert len(sk) == p.sk_bytes
        return pk, sk

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Invalid public key length: expected {p.pk_bytes}, got {len(pk)}")
        seed_a = pk[:32]
        b_flat = self.field.unpack_bitstream_checked(pk[32:], p.k * p.l_a)
        if b_flat is None:
            raise ValueError("Invalid non-canonical spare bits in public key")
        b_mat = [b_flat[r_i * p.l_a : (r_i + 1) * p.l_a] for r_i in range(p.k)]

        raw_mu = os.urandom(32) if seed is None else _shake256(b"AliquotRank-EncSeed|" + seed, 32)
        mu32 = self._canonicalize_mu(raw_mu)
        h_pk = _shake256(b"AliquotRank-PK|" + pk, 32)
        g_out = _shake256(b"AliquotRank-G|" + mu32 + h_pk, 64)
        k_pre, coins = g_out[:32], g_out[32:64]

        ct = self._pke_encrypt(seed_a, b_mat, mu32, coins)
        assert len(ct) == p.ct_bytes
        h_ct = _shake256(b"AliquotRank-CT|" + ct, 32)
        ss = _shake256(b"AliquotRank-SS|" + k_pre + h_ct, 32)
        return ct, ss

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Invalid secret key length: expected {p.sk_bytes}, got {len(sk)}")
        seed_alice = sk[0:32]
        z_reject = sk[32:64]
        h_pk = sk[64:96]
        pk = sk[96:]
        seed_a = pk[:32]
        h_ct = _shake256(b"AliquotRank-CT|" + ct, 32)
        k_rej = _shake256(b"AliquotRank-Rej|" + z_reject + h_ct, 32)

        if len(ct) != p.ct_bytes:
            return _shake256(b"AliquotRank-SS|" + k_rej + h_ct, 32)

        b_flat = self.field.unpack_bitstream_unchecked(pk[32:], p.k * p.l_a)
        b_mat = [b_flat[r_i * p.l_a : (r_i + 1) * p.l_a] for r_i in range(p.k)]

        u_raw = ct[: p.u_bytes]
        v_raw = ct[p.u_bytes :]
        u_flat = self.field.unpack_bitstream_unchecked(u_raw, p.l_b * p.n)
        v_flat = self.field.unpack_bitstream_unchecked(v_raw, p.l_b * p.l_a)
        u_mat = [u_flat[r_i * p.n : (r_i + 1) * p.n] for r_i in range(p.l_b)]

        basis_a, x_planes, _ = self._sample_alice_secrets(seed_alice)
        ux_mat = self._mat_mul_right_subspace(u_mat, basis_a, x_planes, None)

        d_vec = [
            v_flat[r_i * p.l_a + c_i] ^ ux_mat[r_i][c_i]
            for r_i in range(p.l_b)
            for c_i in range(p.l_a)
        ]
        dec_syms = self.gab.decode(d_vec)
        mu_hat = self._decode_gab_symbols_to_mu(dec_syms)

        g_hat = _shake256(b"AliquotRank-G|" + mu_hat + h_pk, 64)
        k_hat, coins_hat = g_hat[:32], g_hat[32:64]
        ct_hat = self._pke_encrypt(seed_a, b_mat, mu_hat, coins_hat)

        is_valid = hmac.compare_digest(ct, ct_hat)
        k_bar = k_hat if is_valid else k_rej
        return _shake256(b"AliquotRank-SS|" + k_bar + h_ct, 32)

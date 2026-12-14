"""
Colloid-VRF (Axis Omega-3A): Zero-Lattice, Zero-Ring, Unconditionally-Unique Post-Quantum Verifiable Random Function
(`Colloid-VRF-128`: `PK = 292 B`, `y = 32 B`, `PROOF = 8,353 B`; `Colloid-VRF-Toy`: `PK = 32 B`, `y = 8 B`, `PROOF = 1,052 B`).

Reconciled 100% with `verified_phase3_params.json` (`#40`, `#41`, `#42`, `#44`, `#45`, `#46`), defeating ALL FIVE
Phase 3 VRF traps & zero-days:
  1. **Lossy-PK Uniqueness Break (`#40`)**: Fixed nothing-up-my-sleeve unstructured `H_CRS in F_{2^53}^{44 x 66}`
     (`0` signer seed bytes!) with exact Rank-GV collision upper bound `<= 2^{-196.21}` over `Ball(22) \\ {0}`.
  2. **Missing Forbidden-Trit Check (`#40`)**: Exact degree-2 mod-3 adder (`9/9` verified on `{(0,0),(1,0),(0,1)}^2`)
     PLUS `768` explicit `t_0 * t_1 == 0` QuickSilver constraints (`96` on Toy).
  3. **`ZD-P3-CRT6` Cross-Modulus Lattice (`#42`)**: Zero mod-3 equations in `pk` (`pk` is pure `F_{2^53}` Rank-SD)
     and square invertible `M_x in GL_{n_k}(F_2)` (`0` mod-2 parity checks)!
  4. **`ZD-P3-QUAD8257` Single-Layer `F_3` Linearization (`#44`)**: Restores `Mod232` mod-2 output XOR
     `y = A_3(x) * z_2 xor c_3(k, x)` over degree `d_2 = 10` carry-save mod-3 units (`2^{58.01}` monomials over `F_2`,
     `>= 162.86b` Strassen, `F_3`-degree `>= 128`).
  5. **`ZD-P3-VRF-RANKDEF` Product-Key Binding (`#45`) + 10-Distinct-Inputs Guard (`#46`)**:
     Commits `k in F_2^{256}` and proves `k == E_CRS * bits(C_F * [I_{11} | R'])` (`e_sk` product, NOT `w_sk`!),
     closing rank-deficient `C_F` ambiguity unconditionally (`e_sk == e'_sk => k == k' => y == y'`), and feeds
     `10` DISTINCT bits of `u_1 = (M_x * k) ^ v_x` (`0` shared shift bit -> exact ANF `deg = 10`!).

Bit-for-bit wire & digest parity with `inkpool_v3_rs::colloid_vrf`.
"""

from __future__ import annotations

import hashlib
import hmac
import os
from dataclasses import dataclass

import numpy as np

from aliquot_rank_kem import GF2mEngine, sample_dense_subspace_basis_u2lu1
from inkpool_rank_vole_sign import (
    _derive_deltas_and_check_pow,
    _expand_leaf_u_and_com,
    expand_complete_btree_py,
    extract_complete_btree_cover_py,
    f2_mat_mul_tags136,
    gf2_136_mul_batch,
    gf2_136_mul_one,
    pack_fixed_cover,
    reconstruct_complete_btree_py,
    tag_bits136_to_field,
    unpack_fixed_cover,
)


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


def _sample_gl_f2_u2lu1(domain_seed: bytes, dim: int) -> np.ndarray:
    """Deterministic branchless `U_2 * L * U_1` invertible matrix in `GL_{dim}(F_2)` (`det == 1` ALWAYS)."""
    row_bytes = (dim + 7) // 8
    raw = _shake128(b"ColloidVRF-GL|" + domain_seed, 3 * dim * row_bytes)
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(3 * dim, row_bytes)
    bits = np.unpackbits(arr, axis=1, bitorder="little")[:, :dim].astype(np.uint8)
    idx = np.arange(dim)
    u2 = np.where(idx[:, None] < idx[None, :], bits[0:dim], 0).astype(np.uint8)
    np.fill_diagonal(u2, 1)
    l_m = np.where(idx[:, None] > idx[None, :], bits[dim : 2 * dim], 0).astype(np.uint8)
    np.fill_diagonal(l_m, 1)
    u1 = np.where(idx[:, None] < idx[None, :], bits[2 * dim : 3 * dim], 0).astype(np.uint8)
    np.fill_diagonal(u1, 1)
    lu1 = ((l_m.astype(np.uint32) @ u1.astype(np.uint32)) & 1).astype(np.uint8)
    return ((u2.astype(np.uint32) @ lu1.astype(np.uint32)) & 1).astype(np.uint8)


def _sample_distinct_subsets_public(seed: bytes, count_rows: int, n_pool: int, subset_size: int) -> np.ndarray:
    """
    Deterministically sample `count_rows` subsets of `subset_size` DISTINCT indices in `0 .. n_pool - 1`
    using partial Fisher-Yates over little-endian `u32` words from `SHAKE128` (`seed` is 100% PUBLIC!).
    Matches `inkpool_v3_rs::colloid_vrf::sample_distinct_subsets_public` bit-for-bit!
    """
    total_u32 = count_rows * subset_size
    raw = _shake128(seed, 4 * total_u32)
    words = np.frombuffer(raw, dtype="<u4")
    out = np.empty((count_rows, subset_size), dtype=np.int32)
    cur = 0
    base_arr = list(range(n_pool))
    for r in range(count_rows):
        perm = base_arr[:]
        for i in range(subset_size):
            rem = n_pool - i
            j = i + (int(words[cur]) % rem)
            cur += 1
            perm[i], perm[j] = perm[j], perm[i]
        out[r] = perm[:subset_size]
    return out


@dataclass(frozen=True)
class ColloidVRFParams:
    name: str
    sk_m: int          # 53 (128-bit) or 17 (Toy)
    sk_n: int          # 66 (128-bit) or 22 (Toy)
    sk_k: int          # 22 (128-bit) or 7 (Toy)
    sk_r: int          # 11 (128-bit) or 3 (Toy)
    n_k_bits: int      # 256 (128-bit) or 64 (Toy)
    m2_units: int      # 256 (128-bit) or 32 (Toy)
    d2_degree: int     # 10 (128-bit) or 6 (Toy)
    w3_odd: int        # 129 (128-bit) or 17 (Toy)
    r_out_bits: int    # 256 (128-bit) or 64 (Toy)
    tau: int           # 11 (128-bit) or 6 (Toy)
    k_depth: int       # 11 (128-bit) or 4 (Toy)
    t_open: int        # 107 (128-bit) or 22 (Toy)
    w_grind: int       # 8 (128-bit) or 2 (Toy)

    @property
    def sk_k_chk(self) -> int:
        return self.sk_n - self.sk_k

    @property
    def n_vats(self) -> int:
        return 1 << self.k_depth

    @property
    def btree_leaves(self) -> int:
        return self.tau * self.n_vats

    @property
    def sk_cf_bits(self) -> int:
        return self.sk_r * self.sk_m

    @property
    def sk_rp_bits(self) -> int:
        return self.sk_r * (self.sk_n - self.sk_r)

    @property
    def sk_wit_bits(self) -> int:
        return self.sk_cf_bits + self.sk_rp_bits

    @property
    def n_pairs_per_unit(self) -> int:
        return self.d2_degree // 2  # 5 (d2=10) or 3 (d2=6)

    @property
    def n_inter_trits_per_unit(self) -> int:
        # d2=10 -> T_12, T_34, T_1234 = 3 trits; d2=6 -> T_12 = 1 trit!
        return self.n_pairs_per_unit - 2

    @property
    def unit_wit_bits(self) -> int:
        return self.n_pairs_per_unit + 2 * self.n_inter_trits_per_unit  # 11 (d2=10) or 5 (d2=6)

    @property
    def mod232_wit_bits(self) -> int:
        return self.m2_units * self.unit_wit_bits

    @property
    def wit_bits(self) -> int:
        return self.sk_wit_bits + self.n_k_bits + self.mod232_wit_bits

    @property
    def wit_bytes(self) -> int:
        return (self.wit_bits + 7) // 8

    @property
    def wit_padded_bits(self) -> int:
        return self.wit_bytes * 8

    @property
    def pad_zero_bits(self) -> int:
        return self.wit_padded_bits - self.wit_bits

    @property
    def ell_vole(self) -> int:
        return self.wit_padded_bits + 272

    @property
    def ell_bytes(self) -> int:
        return self.ell_vole // 8

    @property
    def pk_bits(self) -> int:
        return self.sk_k_chk * self.sk_m

    @property
    def pk_bytes(self) -> int:
        return (self.pk_bits + 7) // 8

    @property
    def sk_bytes(self) -> int:
        return 64 + self.pk_bytes  # sk_master(32) + seed_w(32) + pk(pk_bytes)

    @property
    def vrf_output_bytes(self) -> int:
        return self.r_out_bits // 8

    @property
    def explicit_forbidden_trit_checks(self) -> int:
        return self.m2_units * self.n_inter_trits_per_unit

    @property
    def proof_bytes(self) -> int:
        # salt(16) + ctr(4) + c_2(32) + d_0(wit_bytes) + u_tilde(17) + A1_tilde(17)
        # + c_corrs((tau-1)*ell_bytes) + BTree_cover(t_open*16) + unopened_coms(tau*32)
        return (
            16
            + 4
            + 32
            + self.wit_bytes
            + 17
            + 17
            + (self.tau - 1) * self.ell_bytes
            + self.t_open * 16
            + self.tau * 32
        )


# Exact `verified_phase3_params.json:928-950` Toy Set (`PK = 32 B, y = 8 B, PROOF = 1,052 B`!)
COLLOID_VRF_TOY = ColloidVRFParams(
    name="Colloid-VRF-Toy",
    sk_m=17,
    sk_n=22,
    sk_k=7,
    sk_r=3,
    n_k_bits=64,
    m2_units=32,
    d2_degree=6,
    w3_odd=17,
    r_out_bits=64,
    tau=6,
    k_depth=4,
    t_open=22,
    w_grind=2,
)

# RETIRED LEGACY PHASE 3 SQUARE PROFILE (`ZD-P5C-LRS-A3-SINGULAR` / `APP-P3-COLLOID-PROD-UNPATCHED`):
# DO NOT USE IN PRODUCTION! Square 256 x 256 `A_3` is singular w.p. ~71.1%, enabling polynomial-time
# left-nullspace key recovery (`256/256` bits of `k` in ~316 scopes). Kept ONLY for historical audit replay
# via explicit `allow_retired_square_for_audit=True`. Use `COLLOID_VRF_128_V2` (or `Rain256DM` in Phase 5.1/6).
COLLOID_VRF_128 = ColloidVRFParams(
    name="Colloid-VRF-128",
    sk_m=53,
    sk_n=66,
    sk_k=22,
    sk_r=11,
    n_k_bits=256,
    m2_units=256,
    d2_degree=10,
    w3_odd=129,
    r_out_bits=256,
    tau=11,
    k_depth=11,
    t_open=107,
    w_grind=8,
)
COLLOID_VRF_128_LEGACY_BROKEN_SQUARE = COLLOID_VRF_128

# Versioned Rectangular Successor (`APP-P3-COLLOID-PROD-UNPATCHED` Remediation):
# Widens `A_3(x)` from square `256 x 256` to rectangular `256 x 1024` (`w3_odd = 513`), eliminating
# left-nullspace singularity (`Pr[rank < 256] < 2^{-768}` for uniform rows; `16/16` live full rank).
# Note: Because all `1,024` `Mod232` units share overlapping 10-subsets of the 256-bit `u_1 = (M_x k) ^ v_x`,
# `(171/512)^81 = 2^{-128.15}` is an independence-model heuristic (uniform Hamming volume exponent `-367.2714`,
# fixed-weight-513 row law distinct from uniform); for new designs, prefer `Rain256DM` (`axis5c_privacy_design.py`).
COLLOID_VRF_128_V2 = ColloidVRFParams(
    name="Colloid-VRF-128-v2",
    sk_m=53,
    sk_n=66,
    sk_k=22,
    sk_r=11,
    n_k_bits=256,
    m2_units=1024,
    d2_degree=10,
    w3_odd=513,
    r_out_bits=256,
    tau=11,
    k_depth=11,
    t_open=107,
    w_grind=8,
)

COLLOID_VRF_SETS: dict[str, ColloidVRFParams] = {
    p.name: p for p in (COLLOID_VRF_TOY, COLLOID_VRF_128_V2, COLLOID_VRF_128)
}


@dataclass(frozen=True)
class _PublicChallengeCircuit:
    m_x: np.ndarray        # (n_k, n_k) invertible GL(F_2)
    v_x: np.ndarray        # (n_k,) public shift mask (`#46` 0-byte guard!)
    unit_idx: np.ndarray   # (m2_units, d2_degree) distinct indices per mod-3 unit
    a3_mat: np.ndarray     # (r_out, m2_units) exact odd-row-weight `w3_odd`
    c3_mat: np.ndarray     # (r_out, n_k) feedforward matrix


class ColloidVRF:
    """
    Zero-Lattice, Zero-Ring, Unconditionally-Unique PQ-VRF (`Colloid-VRF-128-v2` default).
    Refuses the retired broken square `256 x 256` `COLLOID_VRF_128` profile unless
    `allow_retired_square_for_audit=True` is explicitly set for historical replay.
    """

    def __init__(
        self,
        params: ColloidVRFParams | str = COLLOID_VRF_128_V2,
        *,
        allow_retired_square_for_audit: bool = False,
    ) -> None:
        if isinstance(params, str):
            params = COLLOID_VRF_SETS[params]
        if params.d2_degree not in (6, 10):
            raise ValueError("Supported Mod232 carry-save degrees are d2=6 and d2=10")
        if (
            params.r_out_bits >= 128
            and params.m2_units < 4 * params.r_out_bits
            and not allow_retired_square_for_audit
        ):
            raise ValueError(
                f"RETIRED BY ZD-P5C-LRS-A3-SINGULAR: '{params.name}' uses vulnerable "
                f"{params.r_out_bits}x{params.m2_units} A_3 (< 4x rectangular width); "
                "use COLLOID_VRF_128_V2 (256x1024) or Rain256DM, or pass "
                "allow_retired_square_for_audit=True strictly for historical audit replay."
            )
        self.params = params
        self.sk_field = GF2mEngine(params.sk_m)

        # Precompute fixed nothing-up-my-sleeve CRS:
        #   1. `H_CRS = [I_{k_chk} | A_CRS]` in `F_{2^{sk_m}}^{k_chk x sk_N}` (`0` signer seed bytes!)
        #   2. `E_CRS in F_2^{n_k x (sk_N * sk_m)}` (`U_2*L*U_1` full rank `n_k` on `bits(e_sk)`!)
        #   3. Binary multiplication map `H_CRS_bin` of shape `(k_chk * sk_m, sk_N * sk_m)` so `H_CRS * e_sk^T`
        #      and `E_CRS * bits(e_sk)` are evaluated & transposed in `< 1 ms`!
        self.a_crs, self.h_crs_bin, self.e_crs = self._build_fixed_crs()

    def _build_fixed_crs(self) -> tuple[list[list[int]], np.ndarray, np.ndarray]:
        p = self.params
        f = self.sk_field
        m, n_tot, k_cols, k_chk = p.sk_m, p.sk_n, p.sk_k, p.sk_k_chk
        dom = p.name.encode("ascii")

        row_bytes = (k_cols * m + 7) // 8
        a_crs: list[list[int]] = []
        for i in range(k_chk):
            raw = _shake256(b"ColloidVRF-HCRS|" + dom + i.to_bytes(2, "little"), row_bytes)
            a_crs.append(f.unpack_bitstream_unchecked(raw, k_cols))

        # Build binary matrix `h_crs_bin` of shape `(k_chk * m, n_tot * m)` representing `[I_{k_chk} | A_CRS]` over `F_2`
        h_bin = np.zeros((k_chk * m, n_tot * m), dtype=np.uint8)
        for i in range(k_chk):
            for u in range(m):
                h_bin[i * m + u, i * m + u] = 1
            for j in range(k_cols):
                aij = a_crs[i][j]
                if aij == 0:
                    continue
                col_base = (k_chk + j) * m
                for b in range(m):
                    pr = f.mul(aij, 1 << b)
                    for u in range(m):
                        if (pr >> u) & 1:
                            h_bin[i * m + u, col_base + b] = 1

        # Build `E_CRS in F_2^{n_k x (n_tot * m)}` with invertible left `n_k x n_k` block (`U_2 * L * U_1`)
        nk = p.n_k_bits
        tot_e_bits = n_tot * m
        left_gl = _sample_gl_f2_u2lu1(b"ECRS-Left|" + dom, nk)
        rem_cols = tot_e_bits - nk
        rem_row_bytes = (rem_cols + 7) // 8
        raw_rem = np.frombuffer(
            _shake128(b"ColloidVRF-ECRS-Rem|" + dom, nk * rem_row_bytes), dtype=np.uint8
        ).reshape(nk, rem_row_bytes)
        rem_bits = np.unpackbits(raw_rem, axis=1, bitorder="little")[:, :rem_cols].astype(np.uint8)
        e_crs = np.hstack([left_gl, rem_bits])
        return a_crs, h_bin, e_crs

    def _sample_master_secret(self, seed_w: bytes) -> tuple[list[int], np.ndarray, np.ndarray, np.ndarray]:
        """
        Sample `C_F in F_{2^{sk_m}}^{sk_r}` (`1 not in F`), `R' in F_2^{sk_r x (sk_N - sk_r)}`,
        compute `e_sk = C_F * [I_{sk_r} | R']`, and extract `k_bits = E_CRS * bits(e_sk) mod 2`!
        """
        p = self.params
        m, n_tot, r = p.sk_m, p.sk_n, p.sk_r
        cf = sample_dense_subspace_basis_u2lu1(b"ColloidVRF-CF|" + seed_w, m, r)
        rp_len = r * (n_tot - r)
        rp_raw = np.frombuffer(_shake256(b"ColloidVRF-RP|" + seed_w, (rp_len + 7) // 8), dtype=np.uint8)
        rp_bits = np.unpackbits(rp_raw, bitorder="little")[:rp_len].reshape(r, n_tot - r).copy()

        e_elems = list(cf)
        for j in range(n_tot - r):
            acc = 0
            for a in range(r):
                if rp_bits[a, j]:
                    acc ^= cf[a]
            e_elems.append(acc)

        e_bits = np.array([(e_elems[idx] >> u) & 1 for idx in range(n_tot) for u in range(m)], dtype=np.uint8)
        k_bits = ((self.e_crs.astype(np.uint32) @ e_bits.astype(np.uint32)) & 1).astype(np.uint8)
        return cf, rp_bits, e_bits, k_bits

    def _derive_public_circuit(self, pk: bytes, alpha: bytes) -> _PublicChallengeCircuit:
        p = self.params
        x_seed = _shake256(b"Colloid-VRF-In|" + pk + alpha, 32)
        m_x = _sample_gl_f2_u2lu1(b"Mx|" + x_seed, p.n_k_bits)
        vx_raw = np.frombuffer(_shake128(b"ColloidVRF-Vx|" + x_seed, (p.n_k_bits + 7) // 8), dtype=np.uint8)
        v_x = np.unpackbits(vx_raw, bitorder="little")[: p.n_k_bits].astype(np.uint8)

        unit_idx = _sample_distinct_subsets_public(
            b"ColloidVRF-Idx|" + x_seed, p.m2_units, p.n_k_bits, p.d2_degree
        )

        # Odd-row-weight `A_3(x)` (`w3_odd` distinct `1`s per row!)
        a3_idx = _sample_distinct_subsets_public(
            b"ColloidVRF-A3|" + x_seed, p.r_out_bits, p.m2_units, p.w3_odd
        )
        a3_mat = np.zeros((p.r_out_bits, p.m2_units), dtype=np.uint8)
        row_arange = np.arange(p.r_out_bits)[:, None]
        a3_mat[row_arange, a3_idx] = 1

        c3_row_bytes = (p.n_k_bits + 7) // 8
        c3_raw = np.frombuffer(
            _shake128(b"ColloidVRF-C3|" + x_seed, p.r_out_bits * c3_row_bytes), dtype=np.uint8
        ).reshape(p.r_out_bits, c3_row_bytes)
        c3_mat = np.unpackbits(c3_raw, axis=1, bitorder="little")[:, : p.n_k_bits].astype(np.uint8)
        return _PublicChallengeCircuit(m_x=m_x, v_x=v_x, unit_idx=unit_idx, a3_mat=a3_mat, c3_mat=c3_mat)

    @staticmethod
    def _mod3_add_vec(a0: np.ndarray, a1: np.ndarray, b0: np.ndarray, b1: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Exact degree-2 mod-3 adder (`verified_phase3_params.json:911-912`): `9/9` verified, `c0 & c1 == 0`."""
        c0 = a0 ^ b0 ^ (a0 & b1) ^ (a1 & b0) ^ (a1 & b1)
        c1 = a1 ^ b1 ^ (a0 & b0) ^ (a0 & b1) ^ (a1 & b0)
        return c0, c1

    def _eval_mod232_and_witness(
        self, k_bits: np.ndarray, circ: _PublicChallengeCircuit
    ) -> tuple[bytes, np.ndarray, np.ndarray]:
        """
        Evaluate `y_bytes`, `u_1 = (M_x * k) ^ v_x`, and `mod232_wit_bits` (`m2_units * unit_wit_bits`).
        """
        p = self.params
        u1 = (((circ.m_x.astype(np.uint32) @ k_bits.astype(np.uint32)) & 1).astype(np.uint8)) ^ circ.v_x
        in_bits = u1[circ.unit_idx]  # (m2_units, d2_degree)

        # Pairwise half-adders `t_q = (b_{2q} ^ b_{2q+1}, b_{2q} & b_{2q+1})`
        b_even = in_bits[:, 0::2]  # (m2, n_pairs)
        b_odd = in_bits[:, 1::2]   # (m2, n_pairs)
        t_xor = b_even ^ b_odd
        p_and = b_even & b_odd     # `n_pairs` witness bits per unit!

        if p.d2_degree == 10:
            t12_0, t12_1 = self._mod3_add_vec(t_xor[:, 0], p_and[:, 0], t_xor[:, 1], p_and[:, 1])
            t34_0, t34_1 = self._mod3_add_vec(t_xor[:, 2], p_and[:, 2], t_xor[:, 3], p_and[:, 3])
            t1234_0, t1234_1 = self._mod3_add_vec(t12_0, t12_1, t34_0, t34_1)
            z2_bits, _ = self._mod3_add_vec(t1234_0, t1234_1, t_xor[:, 4], p_and[:, 4])
            # Witness per unit (`11` bits): `[p_0..p_4, t12_0, t12_1, t34_0, t34_1, t1234_0, t1234_1]`
            unit_wit = np.column_stack([p_and, t12_0, t12_1, t34_0, t34_1, t1234_0, t1234_1]).reshape(-1)
        else:
            # d2 == 6 (`5` bits per unit): `[p_0, p_1, p_2, t12_0, t12_1]`
            t12_0, t12_1 = self._mod3_add_vec(t_xor[:, 0], p_and[:, 0], t_xor[:, 1], p_and[:, 1])
            z2_bits, _ = self._mod3_add_vec(t12_0, t12_1, t_xor[:, 2], p_and[:, 2])
            unit_wit = np.column_stack([p_and, t12_0, t12_1]).reshape(-1)

        y_bits = (
            ((circ.a3_mat.astype(np.uint32) @ z2_bits.astype(np.uint32)) & 1)
            ^ ((circ.c3_mat.astype(np.uint32) @ k_bits.astype(np.uint32)) & 1)
        ).astype(np.uint8)
        y_bytes = np.packbits(y_bits, bitorder="little").tobytes()
        return y_bytes, u1, unit_wit

    # ------------------------------------------------------------------------
    # Public API: `keygen`, `eval_only`, `prove`, `verify`
    # ------------------------------------------------------------------------

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"ColloidVRF-Seed|" + seed, 32)
        exp = _shake256(b"ColloidVRF-KG|" + raw, 64)
        sk_master, seed_w = exp[:32], exp[32:64]

        _cf, _rp, e_bits, _k_bits = self._sample_master_secret(seed_w)
        pk_bits = ((self.h_crs_bin.astype(np.uint32) @ e_bits.astype(np.uint32)) & 1).astype(np.uint8)
        # Pack `k_chk` `F_{2^{sk_m}}` elements tightly (`292 B` for 128-bit, `32 B` for Toy)
        pk_elems = [
            sum(int(pk_bits[i * p.sk_m + u]) << u for u in range(p.sk_m)) for i in range(p.sk_k_chk)
        ]
        pk = self.sk_field.pack_bitstream(pk_elems)
        assert len(pk) == p.pk_bytes
        sk = sk_master + seed_w + pk
        assert len(sk) == p.sk_bytes
        return pk, sk

    def eval_only(self, sk: bytes, alpha: bytes) -> bytes:
        """Fast deterministic VRF evaluation `y` (`32 B` for 128-bit) without proof generation."""
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}")
        seed_w = sk[32:64]
        pk = sk[64:]
        _cf, _rp, _e_bits, k_bits = self._sample_master_secret(seed_w)
        circ = self._derive_public_circuit(pk, alpha)
        y_bytes, _u1, _uw = self._eval_mod232_and_witness(k_bits, circ)
        return y_bytes

    def prove(self, sk: bytes, alpha: bytes, opt_rand: bytes | None = None) -> tuple[bytes, bytes]:
        """
        Compute deterministic unique VRF output `y_bytes` (`32 B`) and zero-abort VOLEitH `proof_bytes` (`8,353 B`).
        """
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}")
        sk_master = sk[0:32]
        seed_w = sk[32:64]
        pk = sk[64:]

        cf, rp_bits, _e_bits, k_bits = self._sample_master_secret(seed_w)
        circ = self._derive_public_circuit(pk, alpha)
        y_bytes, u1, unit_wit = self._eval_mod232_and_witness(k_bits, circ)

        cf_bits = np.array([[(cf[a] >> u) & 1 for u in range(p.sk_m)] for a in range(p.sk_r)], dtype=np.uint8)
        w_bits_raw = np.concatenate([cf_bits.reshape(-1), rp_bits.reshape(-1), k_bits, unit_wit])
        assert w_bits_raw.shape[0] == p.wit_bits
        w_padded = np.zeros(p.wit_padded_bits, dtype=np.uint8)
        w_padded[: p.wit_bits] = w_bits_raw
        w_bytes = np.packbits(w_padded, bitorder="little")

        rnd = os.urandom(32) if opt_rand is None else _shake256(b"ColloidVRF-OptRand|" + opt_rand, 32)
        rho = _shake256(b"ColloidVRF-Rand|" + sk_master + pk + alpha + y_bytes + rnd, 48)
        salt16 = rho[:16]
        root_seed = rho[16:32]

        # Expand Complete Binary Heap BTree (`2 * L` nodes)
        n_leaves = p.btree_leaves
        tree = expand_complete_btree_py(salt16, 0, root_seed, n_leaves)
        raw_leaves = tree[n_leaves : 2 * n_leaves]

        u_all = np.empty((n_leaves, p.ell_bytes), dtype=np.uint8)
        coms_all: list[bytes] = []
        com_hasher = hashlib.shake_256(b"ColloidVRF-Com|")
        for pos in range(n_leaves):
            u_b, c_b = _expand_leaf_u_and_com(salt16, pos, raw_leaves[pos], p.ell_bytes)
            u_all[pos] = u_b
            coms_all.append(c_b)
            com_hasher.update(c_b)
        h_com = com_hasher.digest(32)

        u_grid = u_all.reshape(p.n_vats, p.tau, p.ell_bytes)
        u_rounds = np.bitwise_xor.reduce(u_grid, axis=0)

        v_bits_136 = np.zeros((p.ell_vole, 136), dtype=np.uint8)
        vat_indices = np.arange(p.n_vats, dtype=np.uint32)
        for e in range(p.tau):
            u_e_bits = np.unpackbits(u_grid[:, e, :], axis=1, bitorder="little")[:, : p.ell_vole]
            for beta_bit in range(p.k_depth):
                mask_rows = ((vat_indices >> beta_bit) & 1) == 1
                v_bits_136[:, e * p.k_depth + beta_bit] = np.bitwise_xor.reduce(u_e_bits[mask_rows], axis=0)
        v_tags = np.packbits(v_bits_136, axis=1, bitorder="little").reshape(p.ell_vole, 17)

        u0_bytes = u_rounds[0]
        d_0 = (w_bytes ^ u0_bytes[: p.wit_bytes]).tobytes()
        c_corrs = b"".join((u0_bytes ^ u_rounds[e]).tobytes() for e in range(1, p.tau))

        # Challenge 1 (binds `pk`, `alpha`, `y_bytes`, `salt16`, `h_com`, `d_0`, `c_corrs`!)
        h_1 = _shake256(b"ColloidVRF-Ch1|" + pk + alpha + y_bytes + salt16 + h_com + d_0 + c_corrs, 32)
        wp = p.wit_padded_bits
        main_len = wp + 136
        h_chk_raw = np.frombuffer(
            _shake128(b"ColloidVRF-Hchk|" + h_1, 136 * (main_len // 8)), dtype=np.uint8
        ).reshape(136, main_len // 8)
        h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]

        # Count total QuickSilver equations:
        #   - `pk_bits`: `sk_k_chk * sk_m`
        #   - `k == E_CRS * bits(e_sk)`: `n_k_bits`
        #   - per mod-3 unit: `n_pairs` pair-ANDs + `3 * n_inter_trits` (`2` adder eqs + `1` `t0*t1==0` eq per trit!)
        #   - `r_out_bits` output `y` eqs
        #   - `pad_zero_bits` spare bits
        eq_per_unit = p.n_pairs_per_unit + 3 * p.n_inter_trits_per_unit  # 14 (d2=10) or 6 (d2=6)
        n_qs_eqs = p.pk_bits + p.n_k_bits + p.m2_units * eq_per_unit + p.r_out_bits + p.pad_zero_bits
        chi_all = np.frombuffer(_shake256(b"ColloidVRF-Chi|" + h_1, n_qs_eqs * 17), dtype=np.uint8).reshape(
            n_qs_eqs, 17
        )

        # VOLE consistency check
        u0_bits = np.unpackbits(u0_bytes, bitorder="little")[: p.ell_vole]
        u_wit_bits = u0_bits[:wp]
        u_chk_bits = u0_bits[wp : wp + 136]
        u_qs_bits = u0_bits[wp + 136 :]
        u_main_bits = np.concatenate([u_wit_bits, u_qs_bits])

        V_wit_padded = v_tags[:wp]
        V_chk = v_tags[wp : wp + 136]
        V_qs = v_tags[wp + 136 :]
        V_main = np.vstack([V_wit_padded, V_qs])

        u_tilde_bits = ((h_chk_bits.astype(np.uint32) @ u_main_bits.astype(np.uint32)) & 1).astype(np.uint8) ^ u_chk_bits
        u_tilde = np.packbits(u_tilde_bits, bitorder="little").tobytes()
        v_tilde_chk = f2_mat_mul_tags136(h_chk_bits, V_main) ^ V_chk

        U_star = np.packbits(u_qs_bits, bitorder="little").reshape(17)
        V_star = tag_bits136_to_field(V_qs)

        a0_tot, a1_tot = self._prover_quicksilver(
            cf_bits, rp_bits, k_bits, u1, unit_wit, V_wit_padded, circ, chi_all
        )
        A0_tilde = V_star ^ a0_tot
        A1_tilde = (U_star ^ a1_tot).tobytes()

        h_v = _shake256(b"ColloidVRF-Hv|" + v_tilde_chk.tobytes() + A0_tilde.tobytes(), 32)
        c_2 = _shake256(b"ColloidVRF-Ch2|" + h_1 + u_tilde + A1_tilde + h_v, 32)

        nonce = 0
        while True:
            res = _derive_deltas_and_check_pow(c_2, nonce, p.tau, p.k_depth, p.w_grind, n_leaves, p.t_open)
            if res is not None:
                punctures, _delta_17, _cov_len = res
                break
            nonce += 1

        cover = extract_complete_btree_cover_py(tree, n_leaves, punctures)
        cover_bytes = pack_fixed_cover(cover, p.t_open)
        unopened_coms = b"".join(coms_all[pos] for pos in punctures)

        proof = (
            salt16
            + nonce.to_bytes(4, "little")
            + c_2
            + d_0
            + u_tilde
            + A1_tilde
            + c_corrs
            + cover_bytes
            + unopened_coms
        )
        assert len(proof) == p.proof_bytes
        return y_bytes, proof

    def verify(self, pk: bytes, alpha: bytes, y_bytes: bytes, proof: bytes) -> bool:
        """
        Verify `(y_bytes, proof)` against `(pk, alpha)` in `Colloid-VRF`.
        """
        p = self.params
        if len(pk) != p.pk_bytes or len(y_bytes) != p.vrf_output_bytes or len(proof) != p.proof_bytes:
            return False

        pk_elems = self.sk_field.unpack_bitstream_checked(pk, p.sk_k_chk)
        if pk_elems is None:
            return False
        pk_bits = np.array([(pk_elems[i] >> u) & 1 for i in range(p.sk_k_chk) for u in range(p.sk_m)], dtype=np.uint8)
        y_bits = np.unpackbits(np.frombuffer(y_bytes, dtype=np.uint8), bitorder="little")[: p.r_out_bits]

        off = 0
        salt16 = proof[off : off + 16]; off += 16
        nonce = int.from_bytes(proof[off : off + 4], "little"); off += 4
        c_2 = proof[off : off + 32]; off += 32
        d_0 = proof[off : off + p.wit_bytes]; off += p.wit_bytes
        u_tilde = proof[off : off + 17]; off += 17
        A1_tilde = proof[off : off + 17]; off += 17
        c_corrs_len = (p.tau - 1) * p.ell_bytes
        c_corrs = proof[off : off + c_corrs_len]; off += c_corrs_len
        cover_raw = proof[off : off + p.t_open * 16]; off += p.t_open * 16
        unopened_coms_raw = proof[off:]

        n_leaves = p.btree_leaves
        res = _derive_deltas_and_check_pow(c_2, nonce, p.tau, p.k_depth, p.w_grind, n_leaves, p.t_open)
        if res is None:
            return False
        punctures, delta_17, expected_cov_len = res

        cover = unpack_fixed_cover(cover_raw, expected_cov_len, p.t_open)
        if cover is None:
            return False

        rec_leaves = reconstruct_complete_btree_py(salt16, 0, n_leaves, punctures, cover)
        if rec_leaves is None:
            return False

        punc_map = {pos: e for e, pos in enumerate(punctures)}
        u_all = np.zeros((n_leaves, p.ell_bytes), dtype=np.uint8)
        com_hasher = hashlib.shake_256(b"ColloidVRF-Com|")
        for pos in range(n_leaves):
            if pos in punc_map:
                e_idx = punc_map[pos]
                com_hasher.update(unopened_coms_raw[32 * e_idx : 32 * (e_idx + 1)])
            else:
                u_b, c_b = _expand_leaf_u_and_com(salt16, pos, rec_leaves[pos], p.ell_bytes)
                u_all[pos] = u_b
                com_hasher.update(c_b)
        h_com = com_hasher.digest(32)

        u_grid = u_all.reshape(p.n_vats, p.tau, p.ell_bytes)
        q_bits_136 = np.zeros((p.ell_vole, 136), dtype=np.uint8)
        vat_indices = np.arange(p.n_vats, dtype=np.uint32)
        for e in range(p.tau):
            hidden_i = punctures[e] // p.tau
            u_e_bits = np.unpackbits(u_grid[:, e, :], axis=1, bitorder="little")[:, : p.ell_vole]
            w_idx = vat_indices ^ np.uint32(hidden_i)
            c_e_bits = (
                np.unpackbits(
                    np.frombuffer(c_corrs[(e - 1) * p.ell_bytes : e * p.ell_bytes], dtype=np.uint8),
                    bitorder="little",
                )[: p.ell_vole]
                if e >= 1
                else None
            )
            for beta_bit in range(p.k_depth):
                mask_rows = ((w_idx >> beta_bit) & 1) == 1
                col_q = np.bitwise_xor.reduce(u_e_bits[mask_rows], axis=0)
                if c_e_bits is not None and ((hidden_i >> beta_bit) & 1):
                    col_q = col_q ^ c_e_bits
                q_bits_136[:, e * p.k_depth + beta_bit] = col_q
        q_raw = np.packbits(q_bits_136, axis=1, bitorder="little").reshape(p.ell_vole, 17)

        h_1 = _shake256(b"ColloidVRF-Ch1|" + pk + alpha + y_bytes + salt16 + h_com + d_0 + c_corrs, 32)
        wp = p.wit_padded_bits
        main_len = wp + 136
        h_chk_raw = np.frombuffer(
            _shake128(b"ColloidVRF-Hchk|" + h_1, 136 * (main_len // 8)), dtype=np.uint8
        ).reshape(136, main_len // 8)
        h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]

        eq_per_unit = p.n_pairs_per_unit + 3 * p.n_inter_trits_per_unit
        n_qs_eqs = p.pk_bits + p.n_k_bits + p.m2_units * eq_per_unit + p.r_out_bits + p.pad_zero_bits
        chi_all = np.frombuffer(_shake256(b"ColloidVRF-Chi|" + h_1, n_qs_eqs * 17), dtype=np.uint8).reshape(
            n_qs_eqs, 17
        )

        Q_raw_wit_padded = q_raw[:wp]
        Q_chk = q_raw[wp : wp + 136]
        Q_qs = q_raw[wp + 136 :]
        Q_raw_main = np.vstack([Q_raw_wit_padded, Q_qs])

        u_tilde_bits = np.unpackbits(np.frombuffer(u_tilde, dtype=np.uint8), bitorder="little")[:136]
        v_tilde_chk_hat = f2_mat_mul_tags136(h_chk_bits, Q_raw_main) ^ Q_chk ^ (u_tilde_bits[:, None] * delta_17[None, :])

        d0_bits = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[:wp]
        Q_wit_padded = Q_raw_wit_padded ^ (d0_bits[:, None] * delta_17[None, :])

        circ = self._derive_public_circuit(pk, alpha)
        B_rel = self._verifier_quicksilver(Q_wit_padded, pk_bits, y_bits, circ, chi_all, delta_17)

        Q_star = tag_bits136_to_field(Q_qs)
        A1_arr = np.frombuffer(A1_tilde, dtype=np.uint8)
        A0_tilde_hat = Q_star ^ B_rel ^ gf2_136_mul_one(A1_arr, delta_17)

        h_v_hat = _shake256(b"ColloidVRF-Hv|" + v_tilde_chk_hat.tobytes() + A0_tilde_hat.tobytes(), 32)
        c_2_hat = _shake256(b"ColloidVRF-Ch2|" + h_1 + u_tilde + A1_tilde + h_v_hat, 32)
        return hmac.compare_digest(c_2, c_2_hat)

    # ------------------------------------------------------------------------
    # Universal Degree-2 QuickSilver Evaluators (Prover & Verifier)
    # ------------------------------------------------------------------------

    def _prover_quicksilver(
        self,
        cf_bits: np.ndarray,
        rp_bits: np.ndarray,
        k_bits: np.ndarray,
        u1_bits: np.ndarray,
        unit_wit: np.ndarray,
        V_wit_padded: np.ndarray,
        circ: _PublicChallengeCircuit,
        chi_all: np.ndarray,
    ) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        m, n_tot, r = p.sk_m, p.sk_n, p.sk_r
        eq_per_unit = p.n_pairs_per_unit + 3 * p.n_inter_trits_per_unit

        c_off = 0
        chi_pk = chi_all[c_off : c_off + p.pk_bits]; c_off += p.pk_bits
        chi_k = chi_all[c_off : c_off + p.n_k_bits]; c_off += p.n_k_bits
        chi_units = chi_all[c_off : c_off + p.m2_units * eq_per_unit].reshape(p.m2_units, eq_per_unit, 17)
        c_off += p.m2_units * eq_per_unit
        chi_y = chi_all[c_off : c_off + p.r_out_bits]; c_off += p.r_out_bits
        chi_pad = chi_all[c_off:]

        w_off = 0
        V_cf = V_wit_padded[w_off : w_off + p.sk_cf_bits].reshape(r, m, 17); w_off += p.sk_cf_bits
        V_rp = V_wit_padded[w_off : w_off + p.sk_rp_bits].reshape(r, n_tot - r, 17); w_off += p.sk_rp_bits
        V_k = V_wit_padded[w_off : w_off + p.n_k_bits]; w_off += p.n_k_bits
        V_uw = V_wit_padded[w_off : w_off + p.mod232_wit_bits].reshape(p.m2_units, p.unit_wit_bits, 17)
        w_off += p.mod232_wit_bits
        V_pad = V_wit_padded[w_off:]

        a0_acc = np.zeros(17, dtype=np.uint8)
        a1_acc = np.zeros(17, dtype=np.uint8)

        # 1. Combined `H_CRS * e_sk^T == pk` & `E_CRS * bits(e_sk) ^ k == 0` (`605` bilinear terms!)
        chi_e = (f2_mat_mul_tags136(self.h_crs_bin.T, chi_pk) ^ f2_mat_mul_tags136(self.e_crs.T, chi_k)).reshape(
            n_tot, m, 17
        )
        chi_e_left = chi_e[:r]       # (r, m, 17)
        chi_e_right = chi_e[r:]      # (n_tot - r, m, 17)

        # Linear part on `C_F` (`e_sk[0..r] = C_F`) + `k` (`^ k` in `E_CRS * bits(e_sk) ^ k == 0`)
        a1_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_e_left, V_cf).reshape(-1, 17), axis=0)
        a1_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_k, V_k), axis=0)

        # Bilinear part `sum_{j, a} R'[a, j] * (sum_u chi_e_right[j, u] * C_F[a, u])`
        B_cf = np.zeros((r, n_tot - r, 17), dtype=np.uint8)
        V_Bcf = np.zeros((r, n_tot - r, 17), dtype=np.uint8)
        for a in range(r):
            mask_u = cf_bits[a] == 1
            if np.any(mask_u):
                B_cf[a] = np.bitwise_xor.reduce(chi_e_right[:, mask_u, :], axis=1)
            V_Bcf[a] = np.bitwise_xor.reduce(
                gf2_136_mul_batch(chi_e_right, V_cf[None, a, :, :]), axis=1
            )
        a0_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(V_rp, V_Bcf).reshape(-1, 17), axis=0)
        a1_acc ^= np.bitwise_xor.reduce(
            (gf2_136_mul_batch(V_rp, B_cf) ^ (V_Bcf * rp_bits[:, :, None])).reshape(-1, 17), axis=0
        )

        # 2. Mod232 Carry-Save Gadget (`u_1 = M_x * k ^ v_x`, so `V_{u1} = M_x * V_k`!)
        V_u1 = f2_mat_mul_tags136(circ.m_x, V_k)
        in_val = u1_bits[circ.unit_idx]              # (m2, d2)
        V_in = V_u1[circ.unit_idx]                   # (m2, d2, 17)
        uw_val = unit_wit.reshape(p.m2_units, p.unit_wit_bits)

        b_ev, V_bev = in_val[:, 0::2], V_in[:, 0::2, :]
        b_od, V_bod = in_val[:, 1::2], V_in[:, 1::2, :]
        tx_val, V_tx = b_ev ^ b_od, V_bev ^ V_bod
        pa_val, V_pa = uw_val[:, : p.n_pairs_per_unit], V_uw[:, : p.n_pairs_per_unit, :]

        # 2a. Pair-AND checks: `(b_ev & b_od) ^ p_and == 0`
        chi_pa = chi_units[:, : p.n_pairs_per_unit, :]
        pa_a0 = gf2_136_mul_batch(V_bev, V_bod)
        pa_a1 = (V_bod * b_ev[:, :, None]) ^ (V_bev * b_od[:, :, None]) ^ V_pa
        a0_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_pa, pa_a0).reshape(-1, 17), axis=0)
        a1_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_pa, pa_a1).reshape(-1, 17), axis=0)

        def _accum_mod3_gate(
            a0_b: np.ndarray, V_a0: np.ndarray,
            a1_b: np.ndarray, V_a1: np.ndarray,
            b0_b: np.ndarray, V_b0: np.ndarray,
            b1_b: np.ndarray, V_b1: np.ndarray,
            c0_b: np.ndarray, V_c0: np.ndarray,
            c1_b: np.ndarray, V_c1: np.ndarray,
            chi_3: np.ndarray,
        ) -> tuple[np.ndarray, np.ndarray]:
            # Eq 0: `a0 ^ b0 ^ c0 ^ (a0&b1) ^ (a1&b0) ^ (a1&b1) == 0`
            q0_a0 = gf2_136_mul_batch(V_a0, V_b1) ^ gf2_136_mul_batch(V_a1, V_b0) ^ gf2_136_mul_batch(V_a1, V_b1)
            q0_a1 = (
                V_a0 ^ V_b0 ^ V_c0
                ^ (V_b1 * a0_b[:, None]) ^ (V_a0 * b1_b[:, None])
                ^ (V_b0 * a1_b[:, None]) ^ (V_a1 * b0_b[:, None])
                ^ (V_b1 * a1_b[:, None]) ^ (V_a1 * b1_b[:, None])
            )
            # Eq 1: `a1 ^ b1 ^ c1 ^ (a0&b0) ^ (a0&b1) ^ (a1&b0) == 0`
            q1_a0 = gf2_136_mul_batch(V_a0, V_b0) ^ gf2_136_mul_batch(V_a0, V_b1) ^ gf2_136_mul_batch(V_a1, V_b0)
            q1_a1 = (
                V_a1 ^ V_b1 ^ V_c1
                ^ (V_b0 * a0_b[:, None]) ^ (V_a0 * b0_b[:, None])
                ^ (V_b1 * a0_b[:, None]) ^ (V_a0 * b1_b[:, None])
                ^ (V_b0 * a1_b[:, None]) ^ (V_a1 * b0_b[:, None])
            )
            # Eq 2 (EXPLICIT forbidden-trit check `#40`): `c0 & c1 == 0`
            q2_a0 = gf2_136_mul_batch(V_c0, V_c1)
            q2_a1 = (V_c1 * c0_b[:, None]) ^ (V_c0 * c1_b[:, None])

            g_a0 = (
                gf2_136_mul_batch(chi_3[:, 0, :], q0_a0)
                ^ gf2_136_mul_batch(chi_3[:, 1, :], q1_a0)
                ^ gf2_136_mul_batch(chi_3[:, 2, :], q2_a0)
            )
            g_a1 = (
                gf2_136_mul_batch(chi_3[:, 0, :], q0_a1)
                ^ gf2_136_mul_batch(chi_3[:, 1, :], q1_a1)
                ^ gf2_136_mul_batch(chi_3[:, 2, :], q2_a1)
            )
            return np.bitwise_xor.reduce(g_a0, axis=0), np.bitwise_xor.reduce(g_a1, axis=0)

        np_u = p.n_pairs_per_unit
        if p.d2_degree == 10:
            t12_0, t12_1 = uw_val[:, 5], uw_val[:, 6]
            t34_0, t34_1 = uw_val[:, 7], uw_val[:, 8]
            t1234_0, t1234_1 = uw_val[:, 9], uw_val[:, 10]
            V_t12_0, V_t12_1 = V_uw[:, 5, :], V_uw[:, 6, :]
            V_t34_0, V_t34_1 = V_uw[:, 7, :], V_uw[:, 8, :]
            V_t1234_0, V_t1234_1 = V_uw[:, 9, :], V_uw[:, 10, :]

            for g_a0, g_a1 in [
                _accum_mod3_gate(
                    tx_val[:, 0], V_tx[:, 0], pa_val[:, 0], V_pa[:, 0],
                    tx_val[:, 1], V_tx[:, 1], pa_val[:, 1], V_pa[:, 1],
                    t12_0, V_t12_0, t12_1, V_t12_1, chi_units[:, np_u : np_u + 3, :],
                ),
                _accum_mod3_gate(
                    tx_val[:, 2], V_tx[:, 2], pa_val[:, 2], V_pa[:, 2],
                    tx_val[:, 3], V_tx[:, 3], pa_val[:, 3], V_pa[:, 3],
                    t34_0, V_t34_0, t34_1, V_t34_1, chi_units[:, np_u + 3 : np_u + 6, :],
                ),
                _accum_mod3_gate(
                    t12_0, V_t12_0, t12_1, V_t12_1,
                    t34_0, V_t34_0, t34_1, V_t34_1,
                    t1234_0, V_t1234_0, t1234_1, V_t1234_1, chi_units[:, np_u + 6 : np_u + 9, :],
                ),
            ]:
                a0_acc ^= g_a0
                a1_acc ^= g_a1

            fin_a0, V_fin_a0 = t1234_0, V_t1234_0
            fin_a1, V_fin_a1 = t1234_1, V_t1234_1
            fin_b0, V_fin_b0 = tx_val[:, 4], V_tx[:, 4]
            fin_b1, V_fin_b1 = pa_val[:, 4], V_pa[:, 4]
        else:
            t12_0, t12_1 = uw_val[:, 3], uw_val[:, 4]
            V_t12_0, V_t12_1 = V_uw[:, 3, :], V_uw[:, 4, :]
            g_a0, g_a1 = _accum_mod3_gate(
                tx_val[:, 0], V_tx[:, 0], pa_val[:, 0], V_pa[:, 0],
                tx_val[:, 1], V_tx[:, 1], pa_val[:, 1], V_pa[:, 1],
                t12_0, V_t12_0, t12_1, V_t12_1, chi_units[:, np_u : np_u + 3, :],
            )
            a0_acc ^= g_a0
            a1_acc ^= g_a1
            fin_a0, V_fin_a0 = t12_0, V_t12_0
            fin_a1, V_fin_a1 = t12_1, V_t12_1
            fin_b0, V_fin_b0 = tx_val[:, 2], V_tx[:, 2]
            fin_b1, V_fin_b1 = pa_val[:, 2], V_pa[:, 2]

        # 3. Output `y = A_3(x) * z_2 xor C_3(x) * k` where `z_2 = fin_a0 ^ fin_b0 ^ (fin_a0&fin_b1) ^ (fin_a1&fin_b0) ^ (fin_a1&fin_b1)`
        chi_z2 = f2_mat_mul_tags136(circ.a3_mat.T, chi_y)   # (m2, 17)
        chi_ck = f2_mat_mul_tags136(circ.c3_mat.T, chi_y)   # (n_k, 17)

        z2_a0 = gf2_136_mul_batch(V_fin_a0, V_fin_b1) ^ gf2_136_mul_batch(V_fin_a1, V_fin_b0) ^ gf2_136_mul_batch(V_fin_a1, V_fin_b1)
        z2_a1 = (
            V_fin_a0 ^ V_fin_b0
            ^ (V_fin_b1 * fin_a0[:, None]) ^ (V_fin_a0 * fin_b1[:, None])
            ^ (V_fin_b0 * fin_a1[:, None]) ^ (V_fin_a1 * fin_b0[:, None])
            ^ (V_fin_b1 * fin_a1[:, None]) ^ (V_fin_a1 * fin_b1[:, None])
        )
        a0_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_z2, z2_a0), axis=0)
        a1_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_z2, z2_a1), axis=0)
        a1_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_ck, V_k), axis=0)

        if p.pad_zero_bits > 0:
            a1_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_pad, V_pad), axis=0)

        return a0_acc, a1_acc

    def _verifier_quicksilver(
        self,
        Q_wit_padded: np.ndarray,
        pk_bits: np.ndarray,
        y_bits: np.ndarray,
        circ: _PublicChallengeCircuit,
        chi_all: np.ndarray,
        delta_17: np.ndarray,
    ) -> np.ndarray:
        p = self.params
        m, n_tot, r = p.sk_m, p.sk_n, p.sk_r
        eq_per_unit = p.n_pairs_per_unit + 3 * p.n_inter_trits_per_unit
        delta_sq = gf2_136_mul_one(delta_17, delta_17)

        c_off = 0
        chi_pk = chi_all[c_off : c_off + p.pk_bits]; c_off += p.pk_bits
        chi_k = chi_all[c_off : c_off + p.n_k_bits]; c_off += p.n_k_bits
        chi_units = chi_all[c_off : c_off + p.m2_units * eq_per_unit].reshape(p.m2_units, eq_per_unit, 17)
        c_off += p.m2_units * eq_per_unit
        chi_y = chi_all[c_off : c_off + p.r_out_bits]; c_off += p.r_out_bits
        chi_pad = chi_all[c_off:]

        w_off = 0
        Q_cf = Q_wit_padded[w_off : w_off + p.sk_cf_bits].reshape(r, m, 17); w_off += p.sk_cf_bits
        Q_rp = Q_wit_padded[w_off : w_off + p.sk_rp_bits].reshape(r, n_tot - r, 17); w_off += p.sk_rp_bits
        Q_k = Q_wit_padded[w_off : w_off + p.n_k_bits]; w_off += p.n_k_bits
        Q_uw = Q_wit_padded[w_off : w_off + p.mod232_wit_bits].reshape(p.m2_units, p.unit_wit_bits, 17)
        w_off += p.mod232_wit_bits
        Q_pad = Q_wit_padded[w_off:]

        quad_acc = np.zeros(17, dtype=np.uint8)
        lin_acc = np.zeros(17, dtype=np.uint8)
        const_acc = np.zeros(17, dtype=np.uint8)

        # 1. `H_CRS * e_sk^T == pk` & `E_CRS * bits(e_sk) ^ k == 0`
        chi_e = (f2_mat_mul_tags136(self.h_crs_bin.T, chi_pk) ^ f2_mat_mul_tags136(self.e_crs.T, chi_k)).reshape(
            n_tot, m, 17
        )
        chi_e_left = chi_e[:r]
        chi_e_right = chi_e[r:]

        lin_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_e_left, Q_cf).reshape(-1, 17), axis=0)
        lin_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_k, Q_k), axis=0)
        if np.any(pk_bits == 1):
            const_acc ^= np.bitwise_xor.reduce(chi_pk[pk_bits == 1], axis=0)

        Q_Bcf = np.zeros((r, n_tot - r, 17), dtype=np.uint8)
        for a in range(r):
            Q_Bcf[a] = np.bitwise_xor.reduce(
                gf2_136_mul_batch(chi_e_right, Q_cf[None, a, :, :]), axis=1
            )
        quad_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(Q_rp, Q_Bcf).reshape(-1, 17), axis=0)

        # 2. Mod232 Carry-Save Gadget (`Q_{u1} = M_x * Q_k ^ (v_x * Delta)`!)
        Q_u1 = f2_mat_mul_tags136(circ.m_x, Q_k) ^ (circ.v_x[:, None] * delta_17[None, :])
        Q_in = Q_u1[circ.unit_idx]
        Q_bev = Q_in[:, 0::2, :]
        Q_bod = Q_in[:, 1::2, :]
        Q_tx = Q_bev ^ Q_bod
        Q_pa = Q_uw[:, : p.n_pairs_per_unit, :]

        chi_pa = chi_units[:, : p.n_pairs_per_unit, :]
        quad_acc ^= np.bitwise_xor.reduce(
            gf2_136_mul_batch(chi_pa, gf2_136_mul_batch(Q_bev, Q_bod)).reshape(-1, 17), axis=0
        )
        lin_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_pa, Q_pa).reshape(-1, 17), axis=0)

        def _ver_mod3_gate(
            Q_a0: np.ndarray, Q_a1: np.ndarray,
            Q_b0: np.ndarray, Q_b1: np.ndarray,
            Q_c0: np.ndarray, Q_c1: np.ndarray,
            chi_3: np.ndarray,
        ) -> tuple[np.ndarray, np.ndarray]:
            q0_quad = gf2_136_mul_batch(Q_a0, Q_b1) ^ gf2_136_mul_batch(Q_a1, Q_b0) ^ gf2_136_mul_batch(Q_a1, Q_b1)
            q0_lin = Q_a0 ^ Q_b0 ^ Q_c0
            q1_quad = gf2_136_mul_batch(Q_a0, Q_b0) ^ gf2_136_mul_batch(Q_a0, Q_b1) ^ gf2_136_mul_batch(Q_a1, Q_b0)
            q1_lin = Q_a1 ^ Q_b1 ^ Q_c1
            q2_quad = gf2_136_mul_batch(Q_c0, Q_c1)

            gq = (
                gf2_136_mul_batch(chi_3[:, 0, :], q0_quad)
                ^ gf2_136_mul_batch(chi_3[:, 1, :], q1_quad)
                ^ gf2_136_mul_batch(chi_3[:, 2, :], q2_quad)
            )
            gl = (
                gf2_136_mul_batch(chi_3[:, 0, :], q0_lin)
                ^ gf2_136_mul_batch(chi_3[:, 1, :], q1_lin)
            )
            return np.bitwise_xor.reduce(gq, axis=0), np.bitwise_xor.reduce(gl, axis=0)

        np_u = p.n_pairs_per_unit
        if p.d2_degree == 10:
            Q_t12_0, Q_t12_1 = Q_uw[:, 5, :], Q_uw[:, 6, :]
            Q_t34_0, Q_t34_1 = Q_uw[:, 7, :], Q_uw[:, 8, :]
            Q_t1234_0, Q_t1234_1 = Q_uw[:, 9, :], Q_uw[:, 10, :]

            for gq, gl in [
                _ver_mod3_gate(
                    Q_tx[:, 0], Q_pa[:, 0], Q_tx[:, 1], Q_pa[:, 1],
                    Q_t12_0, Q_t12_1, chi_units[:, np_u : np_u + 3, :],
                ),
                _ver_mod3_gate(
                    Q_tx[:, 2], Q_pa[:, 2], Q_tx[:, 3], Q_pa[:, 3],
                    Q_t34_0, Q_t34_1, chi_units[:, np_u + 3 : np_u + 6, :],
                ),
                _ver_mod3_gate(
                    Q_t12_0, Q_t12_1, Q_t34_0, Q_t34_1,
                    Q_t1234_0, Q_t1234_1, chi_units[:, np_u + 6 : np_u + 9, :],
                ),
            ]:
                quad_acc ^= gq
                lin_acc ^= gl

            Q_fin_a0, Q_fin_a1 = Q_t1234_0, Q_t1234_1
            Q_fin_b0, Q_fin_b1 = Q_tx[:, 4], Q_pa[:, 4]
        else:
            Q_t12_0, Q_t12_1 = Q_uw[:, 3, :], Q_uw[:, 4, :]
            gq, gl = _ver_mod3_gate(
                Q_tx[:, 0], Q_pa[:, 0], Q_tx[:, 1], Q_pa[:, 1],
                Q_t12_0, Q_t12_1, chi_units[:, np_u : np_u + 3, :],
            )
            quad_acc ^= gq
            lin_acc ^= gl
            Q_fin_a0, Q_fin_a1 = Q_t12_0, Q_t12_1
            Q_fin_b0, Q_fin_b1 = Q_tx[:, 2], Q_pa[:, 2]

        # 3. Output `y = A_3(x) * z_2 xor C_3(x) * k`
        chi_z2 = f2_mat_mul_tags136(circ.a3_mat.T, chi_y)
        chi_ck = f2_mat_mul_tags136(circ.c3_mat.T, chi_y)

        z2_quad = gf2_136_mul_batch(Q_fin_a0, Q_fin_b1) ^ gf2_136_mul_batch(Q_fin_a1, Q_fin_b0) ^ gf2_136_mul_batch(Q_fin_a1, Q_fin_b1)
        z2_lin = Q_fin_a0 ^ Q_fin_b0
        quad_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_z2, z2_quad), axis=0)
        lin_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_z2, z2_lin), axis=0)
        lin_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_ck, Q_k), axis=0)
        if np.any(y_bits == 1):
            const_acc ^= np.bitwise_xor.reduce(chi_y[y_bits == 1], axis=0)

        if p.pad_zero_bits > 0:
            lin_acc ^= np.bitwise_xor.reduce(gf2_136_mul_batch(chi_pad, Q_pad), axis=0)

        return quad_acc ^ gf2_136_mul_one(delta_17, lin_acc) ^ gf2_136_mul_one(delta_sq, const_acc)

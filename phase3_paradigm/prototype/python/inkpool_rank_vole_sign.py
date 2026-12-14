"""
InkPool-Rank-VOLE-Sign (Axis Omega-2): Sub-3KB Structure-Free Post-Quantum Signature (`2,930 B` sig, `73 B` PK)
via Single-Syndrome Unstructured F_2-MinRank / F_{2^53}-Rank-SD + All-in-One VOLE-in-the-Head over F_{2^136}
+ Complete Binary Heap Interleaved GGM Batch Tree (`BTree`, `2*L` nodes `1..2*L-1`) + Fiat-Shamir PoW Grinding!

Shatters Phase 2's `4,941 B` (`InkPool-Hypercube-Sign-128`) down to **`2,930 B` (`2.86 KB`)** (`14.0x` smaller
than Phase 1's `41,024 B`, `2.68x` smaller than NIST `SLH-DSA-SHAKE-128s` `7,856 B`, with `PK + Sig = 3,003 B`
beating `ML-DSA-44` `3,732 B` and an **`18.0x` smaller `73 B` public key**!) while preserving ALL InkPool invariants:
  - 0 cyclic / ideal / quasi-cyclic rings (`A` unstructured from 32B SHAKE256 seed)
  - 0 secret algebraic trapdoors, 0 rejection-sampling aborts (`Delta_SD = 0` ideal-VOLE HVZK)
  - Reconciled 100% with `verified_phase3_params.json` & `phase3_ledger.json` (`#40`, `#41`, `#42`, `#45`):
      * Primary (`InkPool-Rank-VOLE-Sign-128`): Unstructured `F_2`-MinRank (`m=42, n=42, r=4, K=1443, k_par=321`),
        `PK = 73 B`, `320`-bit (`40 B`) witness `w = (S_{42x4}, C'_{4x38})`, `0` extra wires, `168` bilinear terms.
      * Companion (`InkPool-RSD-VOLE-Sign-128`): High-rate `F_{2^53}`-Rank-SD (`m=53, N=53, K=45, r=4`),
        `PK = 85 B`, `408`-bit (`51 B`) witness (`U_2*L*U_1` dense `F`, `1 not in F`), `SIG = 3,051 B`.
      * Complete Binary Heap Interleaved `BTree` (`L = tau * 2^K = 22,528` leaves at `22528..45055`, internal
        nodes `1..22527`, `leaf = delta_e * tau + e` -> `0.00%` collisions, `p_open(<=107) = 0.13742`, `w_grind = 8`).
  - Bit-for-bit wire & digest parity with `inkpool_v3_rs::inkpool_rank_vole_sign`.
"""

from __future__ import annotations

import hashlib
import hmac
import os
from dataclasses import dataclass
from typing import Literal

import numpy as np

from aliquot_rank_kem import GF2mEngine, sample_dense_subspace_basis_u2lu1


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


# ============================================================================
# 1. AES-GF(2^8) (0x11B) & Extension Field F_{2^136} = F_{2^8}[Y]/(Y^17 + Y + 2)
# ============================================================================

def _build_aes_gf256_tables() -> tuple[np.ndarray, np.ndarray]:
    mul_tab = np.zeros((256, 256), dtype=np.uint8)
    xtime_tab = np.zeros(256, dtype=np.uint8)
    for a in range(256):
        xtime_tab[a] = ((a << 1) & 0xFF) ^ (0x1B if (a & 0x80) else 0)
        for b in range(256):
            res = 0
            x, y = a, b
            for _ in range(8):
                if y & 1:
                    res ^= x
                x = ((x << 1) & 0xFF) ^ (0x1B if (x & 0x80) else 0)
                y >>= 1
            mul_tab[a, b] = res
    return mul_tab, xtime_tab


_AES_MUL, _AES_XTIME = _build_aes_gf256_tables()


def gf2_136_mul_batch(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a_v = np.broadcast_to(a, np.broadcast_shapes(a.shape, b.shape))
    b_v = np.broadcast_to(b, a_v.shape)
    orig_prefix = a_v.shape[:-1]
    a2 = a_v.reshape(-1, 17)
    b2 = b_v.reshape(-1, 17)
    n_items = a2.shape[0]
    if n_items == 0:
        return np.zeros((*orig_prefix, 17), dtype=np.uint8)

    prod = np.zeros((n_items, 33), dtype=np.uint8)
    for i in range(17):
        ai = a2[:, i : i + 1]
        prod[:, i : i + 17] ^= _AES_MUL[ai, b2]

    for k in range(32, 16, -1):
        ck = prod[:, k]
        prod[:, k - 16] ^= ck
        prod[:, k - 17] ^= _AES_XTIME[ck]

    return prod[:, :17].reshape(*orig_prefix, 17)


def gf2_136_mul_one(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return gf2_136_mul_batch(a[None, :], b[None, :])[0]


_BASIS_136: np.ndarray | None = None


def tag_bits136_to_field(tag_mat_136x17: np.ndarray) -> np.ndarray:
    global _BASIS_136
    if _BASIS_136 is None:
        b = np.zeros((136, 17), dtype=np.uint8)
        for r in range(17):
            for gamma in range(8):
                b[8 * r + gamma, r] = 1 << gamma
        _BASIS_136 = b
    terms = gf2_136_mul_batch(tag_mat_136x17, _BASIS_136)
    return np.bitwise_xor.reduce(terms, axis=0)


def f2_mat_mul_tags136(h_bits: np.ndarray, tags: np.ndarray) -> np.ndarray:
    """Exact binary matrix `h_bits (R, C)` times `tags (C, 17)` over `F_2` (`0` float loss)."""
    rows, cols = h_bits.shape
    assert tags.shape == (cols, 17)
    if rows == 0 or cols == 0:
        return np.zeros((rows, 17), dtype=np.uint8)
    tag_bits = np.unpackbits(tags, axis=1, bitorder="little")  # (cols, 136)
    prod_bits = ((h_bits.astype(np.uint32) @ tag_bits.astype(np.uint32)) & 1).astype(np.uint8)
    return np.packbits(prod_bits, axis=1, bitorder="little").reshape(rows, 17)


# ============================================================================
# 2. Complete Binary Heap Interleaved GGM Batch Tree (`BTree`, `2 * L` nodes)
# ============================================================================
# Array `tree` has length `2 * n_leaves`:
#   - `tree[1]` is root; `tree[1 .. n_leaves]` are internal nodes (`children = 2*k, 2*k+1`)
#   - `tree[n_leaves .. 2 * n_leaves]` are the `n_leaves` active leaves (`pos = 0 .. n_leaves - 1`)!

BTREE_DOMAIN = b"InkPool-RV-BTree|"


def _expand_btree_node(salt16: bytes, tree_id: int, node_idx: int, parent_seed: bytes) -> tuple[bytes, bytes]:
    out = _shake128(
        BTREE_DOMAIN + salt16 + tree_id.to_bytes(2, "little") + node_idx.to_bytes(4, "little") + parent_seed,
        32,
    )
    return out[:16], out[16:]


def expand_complete_btree_py(salt16: bytes, tree_id: int, root_seed: bytes, n_leaves: int) -> list[bytes]:
    assert n_leaves >= 2
    tree = [b"\x00" * 16] * (2 * n_leaves)
    tree[1] = root_seed
    for k in range(1, n_leaves):
        l_s, r_s = _expand_btree_node(salt16, tree_id, k, tree[k])
        tree[2 * k] = l_s
        tree[2 * k + 1] = r_s
    return tree


def compute_complete_puncture_marks(n_leaves: int, punctures: list[int]) -> np.ndarray:
    has_punc = np.zeros(2 * n_leaves, dtype=bool)
    for p in punctures:
        has_punc[n_leaves + p] = True
    for k in range(n_leaves - 1, 0, -1):
        has_punc[k] = has_punc[2 * k] or has_punc[2 * k + 1]
    return has_punc


def count_complete_steiner_cover(n_leaves: int, punctures: list[int]) -> int:
    """Fast `O(tau * log L)` exact Steiner cover count on the `2 * n_leaves` complete binary heap."""
    punc_nodes: set[int] = set()
    for p in punctures:
        u = n_leaves + p
        while u >= 1:
            if u in punc_nodes:
                break
            punc_nodes.add(u)
            u >>= 1
    count = 0
    for u in punc_nodes:
        if u < n_leaves:
            if (2 * u) not in punc_nodes:
                count += 1
            if (2 * u + 1) not in punc_nodes:
                count += 1
    return count


def extract_complete_btree_cover_py(tree: list[bytes], n_leaves: int, punctures: list[int]) -> list[bytes]:
    has_punc = compute_complete_puncture_marks(n_leaves, punctures)
    return [tree[u] for u in range(2, 2 * n_leaves) if (not has_punc[u]) and has_punc[u >> 1]]


def reconstruct_complete_btree_py(
    salt16: bytes,
    tree_id: int,
    n_leaves: int,
    punctures: list[int],
    cover: list[bytes],
) -> list[bytes] | None:
    has_punc = compute_complete_puncture_marks(n_leaves, punctures)
    tree = [b"\x00" * 16] * (2 * n_leaves)
    cursor = 0
    for u in range(2, 2 * n_leaves):
        if (not has_punc[u]) and has_punc[u >> 1]:
            if cursor >= len(cover):
                return None
            tree[u] = cover[cursor]
            cursor += 1
    if cursor != len(cover):
        return None

    for k in range(2, n_leaves):
        if not has_punc[k]:
            l_s, r_s = _expand_btree_node(salt16, tree_id, k, tree[k])
            tree[2 * k] = l_s
            tree[2 * k + 1] = r_s
    return tree[n_leaves : 2 * n_leaves]


def pack_fixed_cover(cover: list[bytes], max_open: int) -> bytes:
    assert len(cover) <= max_open
    return b"".join(cover) + b"\x00" * (16 * (max_open - len(cover)))


def unpack_fixed_cover(raw: bytes, expected_len: int, max_open: int) -> list[bytes] | None:
    if len(raw) != 16 * max_open or expected_len > max_open:
        return None
    if any(b != 0 for b in raw[16 * expected_len :]):
        return None
    return [raw[16 * i : 16 * (i + 1)] for i in range(expected_len)]


def _expand_leaf_u_and_com(salt16: bytes, pos: int, leaf_seed: bytes, ell_bytes: int) -> tuple[np.ndarray, bytes]:
    out = _shake128(
        b"InkPool-RV-Leaf|" + salt16 + pos.to_bytes(4, "little") + leaf_seed,
        ell_bytes + 32,
    )
    return np.frombuffer(out[:ell_bytes], dtype=np.uint8).copy(), out[ell_bytes:]


def _derive_deltas_and_check_pow(
    c_2: bytes, nonce: int, tau: int, k_depth: int, w_grind: int, n_leaves: int, t_open: int
) -> tuple[list[int], np.ndarray, int] | None:
    """
    Check `w_grind` leading zero bits + extract `tau` `k_depth`-bit indices `deltas[0..tau]`,
    enforcing `Delta != 0` and `steiner_cover_len <= t_open` on the `2 * n_leaves` complete binary heap!
    """
    n_bytes_hash = 4 + ((tau * k_depth + 7) // 8)
    dig = _shake256(b"InkPool-RV-Grind|" + c_2 + nonce.to_bytes(4, "little"), n_bytes_hash)
    pow_val = int.from_bytes(dig[:4], "little")
    if w_grind > 0 and (pow_val & ((1 << w_grind) - 1)) != 0:
        return None

    chal_int = int.from_bytes(dig[4:], "little")
    mask_k = (1 << k_depth) - 1
    b_chal = tau * k_depth
    chal_masked = chal_int & ((1 << b_chal) - 1)
    if chal_masked == 0:
        return None

    punctures = [((chal_masked >> (e * k_depth)) & mask_k) * tau + e for e in range(tau)]
    cover_len = count_complete_steiner_cover(n_leaves, punctures)
    if cover_len > t_open:
        return None

    delta_17 = np.frombuffer(chal_masked.to_bytes(17, "little"), dtype=np.uint8).copy()
    return punctures, delta_17, cover_len


# ============================================================================
# 3. Parameter Sets & Protocol (`F_2`-MinRank Primary + `F_{2^53}`-RSD Companion)
# ============================================================================

@dataclass(frozen=True)
class InkPoolRankVoleParams:
    name: str
    mode: Literal["f2_minrank", "f2m_rsd"]
    m_dim: int        # matrix rows m (MinRank) OR field degree m (RSD)
    n_dim: int        # matrix cols n (MinRank) OR code length N (RSD)
    r_rank: int       # target rank r
    k_par: int        # binary parity equations (MinRank: 321) OR F_{2^m} syndromes N-K (RSD: 8)
    tau: int          # VOLE repetitions (11)
    k_depth: int      # per-repetition log2 leaves (11 -> 2048 vats)
    t_open: int       # capped Steiner cover nodes (107)
    w_grind: int      # Fiat-Shamir PoW zero bits on Ch2 (8)

    @property
    def n_vats(self) -> int:
        return 1 << self.k_depth

    @property
    def btree_leaves(self) -> int:
        return self.tau * self.n_vats

    @property
    def b_chal_bits(self) -> int:
        return self.tau * self.k_depth

    @property
    def wit_bits(self) -> int:
        if self.mode == "f2_minrank":
            return self.m_dim * self.r_rank + self.r_rank * (self.n_dim - self.r_rank)
        return self.r_rank * self.m_dim + (self.n_dim - self.r_rank) * self.r_rank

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
    def syn_bits(self) -> int:
        return self.k_par if self.mode == "f2_minrank" else (self.k_par * self.m_dim)

    @property
    def syn_bytes(self) -> int:
        return (self.syn_bits + 7) // 8

    @property
    def ell_vole(self) -> int:
        return self.wit_padded_bits + 272

    @property
    def ell_bytes(self) -> int:
        return self.ell_vole // 8

    @property
    def pk_bytes(self) -> int:
        return 32 + self.syn_bytes

    @property
    def sk_bytes(self) -> int:
        return 96 + self.pk_bytes

    @property
    def sig_bytes(self) -> int:
        # Exact `phase3_ledger.json:223` & `verified_phase3_params.json:778-784` layout:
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


# Exact `phase3_ledger.json` v3.2.1 Toy Set (`m_r=16, n_c=16, r=2, k_par=64, wit=60b->8B, tau=6, K=5, L=192, T_open=26, PK=40 B, SIG=912 B`!)
INKPOOL_RANK_SIGN_TOY = InkPoolRankVoleParams(
    name="InkPool-Rank-VOLE-Sign-Toy",
    mode="f2_minrank",
    m_dim=16,
    n_dim=16,
    r_rank=2,
    k_par=64,
    tau=6,
    k_depth=5,
    t_open=26,
    w_grind=3,
)

# Primary Sub-3KB 128-bit Set (`verified_phase3_params.json` & `phase3_ledger.json`: PK = 73 B, SIG = 2,930 B exact!)
INKPOOL_RANK_SIGN_128 = InkPoolRankVoleParams(
    name="InkPool-Rank-VOLE-Sign-128",
    mode="f2_minrank",
    m_dim=42,
    n_dim=42,
    r_rank=4,
    k_par=321,
    tau=11,
    k_depth=11,
    t_open=107,
    w_grind=8,
)

# Companion F_{2^53}-RSD 128-bit Set (`verified_phase3_params.json` & `phase3_ledger.json`: PK = 85 B, SIG = 3,051 B exact!)
INKPOOL_RANK_RSD_SIGN_128 = InkPoolRankVoleParams(
    name="InkPool-Rank-RSD-Sign-128",
    mode="f2m_rsd",
    m_dim=53,
    n_dim=53,
    r_rank=4,
    k_par=8,
    tau=11,
    k_depth=11,
    t_open=107,
    w_grind=8,
)
INKPOOL_RSD_VOLE_SIGN_128 = INKPOOL_RANK_RSD_SIGN_128

INKPOOL_RANK_SIGN_SETS: dict[str, InkPoolRankVoleParams] = {
    p.name: p for p in (INKPOOL_RANK_SIGN_TOY, INKPOOL_RANK_SIGN_128, INKPOOL_RANK_RSD_SIGN_128)
}
INKPOOL_RANK_SIGN_SETS["InkPool-RSD-VOLE-Sign-128"] = INKPOOL_RANK_RSD_SIGN_128


class InkPoolRankVoleSign:
    """
    Sub-3KB All-in-One VOLEitH Signature (`InkPool-Rank-VOLE-Sign-128`: `73 B` PK, `2,930 B` Sig;
    `InkPool-RSD-VOLE-Sign-128`: `85 B` PK, `3,051 B` Sig).
    """

    def __init__(self, params: InkPoolRankVoleParams | str = INKPOOL_RANK_SIGN_128) -> None:
        if isinstance(params, str):
            params = INKPOOL_RANK_SIGN_SETS[params]
        self.params = params
        self._rsd_field = GF2mEngine(params.m_dim) if params.mode == "f2m_rsd" else None

    def _expand_minrank_right_a(self, seed_h: bytes) -> np.ndarray:
        p = self.params
        total_cells = p.m_dim * p.n_dim
        k_free = total_cells - p.k_par
        row_bytes = (k_free + 7) // 8
        raw = np.frombuffer(_shake256(b"InkPool-RV-MRA|" + seed_h, p.k_par * row_bytes), dtype=np.uint8).reshape(
            p.k_par, row_bytes
        )
        return np.unpackbits(raw, axis=1, bitorder="little")[:, :k_free].astype(np.uint8)

    def _sample_minrank_witness(self, seed_w: bytes) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        p = self.params
        m, n, r = p.m_dim, p.n_dim, p.r_rank
        s_raw = np.frombuffer(_shake256(b"InkPool-RV-MRS|" + seed_w, ((m * r + 7) // 8) + 8), dtype=np.uint8)
        s_bits = np.unpackbits(s_raw, bitorder="little")[: m * r].reshape(m, r).copy()
        top_seeds = sample_dense_subspace_basis_u2lu1(b"MRS-Top|" + seed_w, r, r)
        for a in range(r):
            for b in range(r):
                s_bits[a, b] = (top_seeds[a] >> b) & 1

        cp_len = r * (n - r)
        cp_raw = np.frombuffer(_shake256(b"InkPool-RV-MRC|" + seed_w, (cp_len + 7) // 8), dtype=np.uint8)
        cp_bits = np.unpackbits(cp_raw, bitorder="little")[:cp_len].reshape(r, n - r).copy()

        w_bits_raw = np.concatenate([s_bits.reshape(-1), cp_bits.reshape(-1)])
        w_padded = np.zeros(p.wit_padded_bits, dtype=np.uint8)
        w_padded[: p.wit_bits] = w_bits_raw
        w_bytes = np.packbits(w_padded, bitorder="little")
        return s_bits, cp_bits, w_bytes

    def _minrank_syndrome(self, a_mat: np.ndarray, s_bits: np.ndarray, cp_bits: np.ndarray) -> bytes:
        p = self.params
        r = p.r_rank
        c_full = np.hstack([np.eye(r, dtype=np.uint8), cp_bits])
        e_mat = ((s_bits.astype(np.uint32) @ c_full.astype(np.uint32)) & 1).astype(np.uint8)
        e_flat = e_mat.reshape(-1)
        e_l, e_r = e_flat[: p.k_par], e_flat[p.k_par :]
        y_bits = (e_l ^ ((a_mat.astype(np.uint32) @ e_r.astype(np.uint32)) & 1)).astype(np.uint8)
        return np.packbits(y_bits, bitorder="little").tobytes()

    def _expand_rsd_right_a(self, seed_h: bytes) -> list[list[int]]:
        p = self.params
        assert self._rsd_field is not None
        k_cols = p.n_dim - p.k_par
        row_bytes = (k_cols * p.m_dim + 7) // 8
        rows: list[list[int]] = []
        for i in range(p.k_par):
            raw = _shake256(b"InkPool-RV-RSDA|" + seed_h + i.to_bytes(2, "little"), row_bytes)
            rows.append(self._rsd_field.unpack_bitstream_unchecked(raw, k_cols))
        return rows

    def _sample_rsd_witness(self, seed_w: bytes) -> tuple[list[int], np.ndarray, np.ndarray]:
        p = self.params
        m, n, r = p.m_dim, p.n_dim, p.r_rank
        beta = sample_dense_subspace_basis_u2lu1(b"RSD-Beta|" + seed_w, m, r)
        beta_bits = np.array([[(beta[a] >> b) & 1 for b in range(m)] for a in range(r)], dtype=np.uint8)
        cf_len = (n - r) * r
        cf_raw = np.frombuffer(_shake256(b"InkPool-RV-RSDC|" + seed_w, (cf_len + 7) // 8), dtype=np.uint8)
        cf_bits = np.unpackbits(cf_raw, bitorder="little")[:cf_len].reshape(n - r, r).copy()

        w_bits_raw = np.concatenate([beta_bits.reshape(-1), cf_bits.reshape(-1)])
        w_padded = np.zeros(p.wit_padded_bits, dtype=np.uint8)
        w_padded[: p.wit_bits] = w_bits_raw
        w_bytes = np.packbits(w_padded, bitorder="little")
        return beta, cf_bits, w_bytes

    def _rsd_syndrome(self, a_mat: list[list[int]], beta: list[int], cf_bits: np.ndarray) -> bytes:
        p = self.params
        f = self._rsd_field
        assert f is not None
        n, r, kp = p.n_dim, p.r_rank, p.k_par
        e_vec = [0] * n
        for idx in range(n - r):
            acc = 0
            for a in range(r):
                if cf_bits[idx, a]:
                    acc ^= beta[a]
            e_vec[idx] = acc
        for a in range(r):
            e_vec[n - r + a] = beta[a]

        y_elems = [0] * kp
        e_r = e_vec[kp:]
        for i in range(kp):
            acc = e_vec[i]
            a_row = a_mat[i]
            for j, er_j in enumerate(e_r):
                if er_j:
                    acc ^= f.mul(a_row[j], er_j)
            y_elems[i] = acc
        return f.pack_bitstream(y_elems)

    def _build_rsd_bilinear_weights(self, a_mat: list[list[int]], chi_mat: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        f = self._rsd_field
        assert f is not None
        m, n, r, kp = p.m_dim, p.n_dim, p.r_rank, p.k_par
        chi_3d = chi_mat.reshape(kp, m, 17)
        k_cols = n - kp
        col_w = np.zeros((k_cols, m, 17), dtype=np.uint8)
        for j in range(k_cols):
            p_bits = np.zeros((m, kp * m), dtype=np.uint8)
            for i in range(kp):
                aij = a_mat[i][j]
                if aij == 0:
                    continue
                for b in range(m):
                    pr = f.mul(aij, 1 << b)
                    for u in range(m):
                        if (pr >> u) & 1:
                            p_bits[b, i * m + u] = 1
            col_w[j] = f2_mat_mul_tags136(p_bits, chi_mat)

        m_quad = np.zeros((n - r, m, 17), dtype=np.uint8)
        m_quad[:kp] = chi_3d
        m_quad[kp:] = col_w[: n - r - kp]
        l_lin = col_w[n - r - kp :]
        return m_quad, l_lin

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"InkPool-RV-Seed|" + seed, 32)
        exp = _shake256(b"InkPool-RV-KG|" + raw, 96)
        seed_h, seed_w, sk_master = exp[0:32], exp[32:64], exp[64:96]

        if p.mode == "f2_minrank":
            a_mat = self._expand_minrank_right_a(seed_h)
            s_bits, cp_bits, _ = self._sample_minrank_witness(seed_w)
            y_bytes = self._minrank_syndrome(a_mat, s_bits, cp_bits)
        else:
            a_rsd = self._expand_rsd_right_a(seed_h)
            beta, cf_bits, _ = self._sample_rsd_witness(seed_w)
            y_bytes = self._rsd_syndrome(a_rsd, beta, cf_bits)

        pk = seed_h + y_bytes
        assert len(pk) == p.pk_bytes
        tr = _shake256(b"InkPool-RV-PK|" + pk, 32)
        sk = sk_master + seed_w + tr + pk
        assert len(sk) == p.sk_bytes
        return pk, sk

    def sign(self, sk: bytes, message: bytes, opt_rand: bytes | None = None) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}")
        sk_master = sk[0:32]
        seed_w = sk[32:64]
        tr = sk[64:96]
        pk = sk[96:]
        seed_h = pk[:32]

        rnd = os.urandom(32) if opt_rand is None else _shake256(b"InkPool-RV-OptRand|" + opt_rand, 32)
        rho = _shake256(b"InkPool-RV-Rand|" + sk_master + tr + message + rnd, 48)
        salt16 = rho[:16]
        root_seed = rho[16:32]

        if p.mode == "f2_minrank":
            a_mr = self._expand_minrank_right_a(seed_h)
            s_bits, cp_bits, w_bytes = self._sample_minrank_witness(seed_w)
        else:
            a_rsd = self._expand_rsd_right_a(seed_h)
            beta, cf_bits, w_bytes = self._sample_rsd_witness(seed_w)

        # Expand Complete Binary Heap BTree (`2 * L` nodes `1..2L-1`, leaves at `L..2L-1`)
        n_leaves = p.btree_leaves
        tree = expand_complete_btree_py(salt16, 0, root_seed, n_leaves)
        raw_leaves = tree[n_leaves : 2 * n_leaves]

        u_all = np.empty((n_leaves, p.ell_bytes), dtype=np.uint8)
        coms_all: list[bytes] = []
        com_hasher = hashlib.shake_256(b"InkPool-RV-Com|")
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

        # Challenge 1 -> `H_chk` and independent `chi` (`syn_bits + pad_zero_bits` elements in `F_{2^136}`)
        h_1 = _shake256(b"InkPool-RV-Ch1|" + tr + message + salt16 + h_com + d_0 + c_corrs, 32)
        wp = p.wit_padded_bits
        main_len = wp + 136
        h_chk_raw = np.frombuffer(
            _shake128(b"InkPool-RV-Hchk|" + h_1, 136 * (main_len // 8)), dtype=np.uint8
        ).reshape(136, main_len // 8)
        h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]
        total_chi = p.syn_bits + p.pad_zero_bits
        chi_all = np.frombuffer(_shake256(b"InkPool-RV-Chi|" + h_1, total_chi * 17), dtype=np.uint8).reshape(
            total_chi, 17
        )
        chi_mat = chi_all[: p.syn_bits]
        chi_pad = chi_all[p.syn_bits :]

        u0_bits = np.unpackbits(u0_bytes, bitorder="little")[: p.ell_vole]
        u_wit_bits = u0_bits[:wp]
        u_chk_bits = u0_bits[wp : wp + 136]
        u_qs_bits = u0_bits[wp + 136 :]
        u_main_bits = np.concatenate([u_wit_bits, u_qs_bits])

        V_wit_padded = v_tags[:wp]
        V_wit = V_wit_padded[: p.wit_bits]
        V_pad = V_wit_padded[p.wit_bits :]
        V_chk = v_tags[wp : wp + 136]
        V_qs = v_tags[wp + 136 :]
        V_main = np.vstack([V_wit_padded, V_qs])

        u_tilde_bits = ((h_chk_bits.astype(np.uint32) @ u_main_bits.astype(np.uint32)) & 1).astype(np.uint8) ^ u_chk_bits
        u_tilde = np.packbits(u_tilde_bits, bitorder="little").tobytes()
        v_tilde_chk = f2_mat_mul_tags136(h_chk_bits, V_main) ^ V_chk

        U_star = np.packbits(u_qs_bits, bitorder="little").reshape(17)
        V_star = tag_bits136_to_field(V_qs)

        if p.mode == "f2_minrank":
            m, n, r = p.m_dim, p.n_dim, p.r_rank
            w_flat = np.zeros((m * n, 17), dtype=np.uint8)
            w_flat[: p.k_par] = chi_mat
            w_flat[p.k_par :] = f2_mat_mul_tags136(a_mr.T, chi_mat)
            W_mat = w_flat.reshape(m, n, 17)
            W_left = W_mat[:, :r, :]
            W_right = W_mat[:, r:, :]

            V_S = V_wit[: m * r].reshape(m, r, 17)
            V_Cp = V_wit[m * r :].reshape(r, n - r, 17)

            R_val = np.zeros((m, r, 17), dtype=np.uint8)
            V_R = np.zeros((m, r, 17), dtype=np.uint8)
            for a in range(r):
                mask_j = cp_bits[a] == 1
                if np.any(mask_j):
                    R_val[:, a, :] = np.bitwise_xor.reduce(W_right[:, mask_j, :], axis=1)
                V_R[:, a, :] = np.bitwise_xor.reduce(
                    gf2_136_mul_batch(W_right, V_Cp[None, a, :, :]), axis=1
                )

            a0_terms = gf2_136_mul_batch(V_S, V_R).reshape(-1, 17)
            t_vr = gf2_136_mul_batch(V_S, R_val)
            t_sv = V_R * s_bits[:, :, None]
            t_lin = gf2_136_mul_batch(W_left, V_S)
            a1_terms = (t_vr ^ t_sv ^ t_lin).reshape(-1, 17)
        else:
            m, n, r = p.m_dim, p.n_dim, p.r_rank
            m_quad, l_lin = self._build_rsd_bilinear_weights(a_rsd, chi_mat)
            beta_bits = np.array([[(beta[a] >> b) & 1 for b in range(m)] for a in range(r)], dtype=np.uint8)
            V_beta = V_wit[: r * m].reshape(r, m, 17)
            V_cf = V_wit[r * m :].reshape(n - r, r, 17)

            B_val = np.zeros((n - r, r, 17), dtype=np.uint8)
            V_B = np.zeros((n - r, r, 17), dtype=np.uint8)
            for a in range(r):
                mask_b = beta_bits[a] == 1
                if np.any(mask_b):
                    B_val[:, a, :] = np.bitwise_xor.reduce(m_quad[:, mask_b, :], axis=1)
                V_B[:, a, :] = np.bitwise_xor.reduce(
                    gf2_136_mul_batch(m_quad, V_beta[None, a, :, :]), axis=1
                )

            a0_terms = gf2_136_mul_batch(V_cf, V_B).reshape(-1, 17)
            t_vb = gf2_136_mul_batch(V_cf, B_val)
            t_cv = V_B * cf_bits[:, :, None]
            a1_quad = (t_vb ^ t_cv).reshape(-1, 17)
            a1_lin = gf2_136_mul_batch(l_lin, V_beta).reshape(-1, 17)
            a1_terms = np.vstack([a1_quad, a1_lin])

        if p.pad_zero_bits > 0:
            a1_pad = gf2_136_mul_batch(chi_pad, V_pad)
            a1_terms = np.vstack([a1_terms, a1_pad])

        A0_tilde = V_star ^ np.bitwise_xor.reduce(a0_terms, axis=0)
        A1_tilde_arr = U_star ^ np.bitwise_xor.reduce(a1_terms, axis=0)
        A1_tilde = A1_tilde_arr.tobytes()

        h_v = _shake256(b"InkPool-RV-Hv|" + v_tilde_chk.tobytes() + A0_tilde.tobytes(), 32)
        c_2 = _shake256(b"InkPool-RV-Ch2|" + h_1 + u_tilde + A1_tilde + h_v, 32)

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

        sig = (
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
        assert len(sig) == p.sig_bytes
        return sig

    def verify(self, pk: bytes, message: bytes, signature: bytes) -> bool:
        p = self.params
        if len(pk) != p.pk_bytes or len(signature) != p.sig_bytes:
            return False

        seed_h = pk[:32]
        y_raw = pk[32:]
        rem_syn = p.syn_bits & 7
        if rem_syn != 0 and (y_raw[-1] & (~((1 << rem_syn) - 1) & 0xFF)) != 0:
            return False

        tr = _shake256(b"InkPool-RV-PK|" + pk, 32)

        off = 0
        salt16 = signature[off : off + 16]; off += 16
        nonce = int.from_bytes(signature[off : off + 4], "little"); off += 4
        c_2 = signature[off : off + 32]; off += 32
        d_0 = signature[off : off + p.wit_bytes]; off += p.wit_bytes
        u_tilde = signature[off : off + 17]; off += 17
        A1_tilde = signature[off : off + 17]; off += 17
        c_corrs_len = (p.tau - 1) * p.ell_bytes
        c_corrs = signature[off : off + c_corrs_len]; off += c_corrs_len
        cover_raw = signature[off : off + p.t_open * 16]; off += p.t_open * 16
        unopened_coms_raw = signature[off:]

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
        com_hasher = hashlib.shake_256(b"InkPool-RV-Com|")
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

        h_1 = _shake256(b"InkPool-RV-Ch1|" + tr + message + salt16 + h_com + d_0 + c_corrs, 32)
        wp = p.wit_padded_bits
        main_len = wp + 136
        h_chk_raw = np.frombuffer(
            _shake128(b"InkPool-RV-Hchk|" + h_1, 136 * (main_len // 8)), dtype=np.uint8
        ).reshape(136, main_len // 8)
        h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]
        total_chi = p.syn_bits + p.pad_zero_bits
        chi_all = np.frombuffer(_shake256(b"InkPool-RV-Chi|" + h_1, total_chi * 17), dtype=np.uint8).reshape(
            total_chi, 17
        )
        chi_mat = chi_all[: p.syn_bits]
        chi_pad = chi_all[p.syn_bits :]

        Q_raw_wit_padded = q_raw[:wp]
        Q_chk = q_raw[wp : wp + 136]
        Q_qs = q_raw[wp + 136 :]
        Q_raw_main = np.vstack([Q_raw_wit_padded, Q_qs])

        u_tilde_bits = np.unpackbits(np.frombuffer(u_tilde, dtype=np.uint8), bitorder="little")[:136]
        v_tilde_chk_hat = f2_mat_mul_tags136(h_chk_bits, Q_raw_main) ^ Q_chk ^ (u_tilde_bits[:, None] * delta_17[None, :])

        d0_bits = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[:wp]
        Q_wit_padded = Q_raw_wit_padded ^ (d0_bits[:, None] * delta_17[None, :])
        Q_wit = Q_wit_padded[: p.wit_bits]
        Q_pad = Q_wit_padded[p.wit_bits :]

        if p.mode == "f2_minrank":
            m, n, r = p.m_dim, p.n_dim, p.r_rank
            a_mr = self._expand_minrank_right_a(seed_h)
            y_bits = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[: p.syn_bits]
            Y_chi = (
                np.bitwise_xor.reduce(chi_mat[y_bits == 1], axis=0)
                if np.any(y_bits == 1)
                else np.zeros(17, dtype=np.uint8)
            )

            w_flat = np.zeros((m * n, 17), dtype=np.uint8)
            w_flat[: p.k_par] = chi_mat
            w_flat[p.k_par :] = f2_mat_mul_tags136(a_mr.T, chi_mat)
            W_mat = w_flat.reshape(m, n, 17)
            W_left = W_mat[:, :r, :]
            W_right = W_mat[:, r:, :]

            Q_S = Q_wit[: m * r].reshape(m, r, 17)
            Q_Cp = Q_wit[m * r :].reshape(r, n - r, 17)
            Q_R = np.zeros((m, r, 17), dtype=np.uint8)
            for a in range(r):
                Q_R[:, a, :] = np.bitwise_xor.reduce(
                    gf2_136_mul_batch(W_right, Q_Cp[None, a, :, :]), axis=1
                )

            quad_sum = np.bitwise_xor.reduce(gf2_136_mul_batch(Q_S, Q_R).reshape(-1, 17), axis=0)
            lin_sum = np.bitwise_xor.reduce(gf2_136_mul_batch(W_left, Q_S).reshape(-1, 17), axis=0)
        else:
            m, n, r = p.m_dim, p.n_dim, p.r_rank
            a_rsd = self._expand_rsd_right_a(seed_h)
            assert self._rsd_field is not None
            y_elems = self._rsd_field.unpack_bitstream_unchecked(y_raw, p.k_par)
            y_bits = np.array(
                [(y_elems[i] >> u) & 1 for i in range(p.k_par) for u in range(m)], dtype=np.uint8
            )
            Y_chi = (
                np.bitwise_xor.reduce(chi_mat[y_bits == 1], axis=0)
                if np.any(y_bits == 1)
                else np.zeros(17, dtype=np.uint8)
            )
            m_quad, l_lin = self._build_rsd_bilinear_weights(a_rsd, chi_mat)
            Q_beta = Q_wit[: r * m].reshape(r, m, 17)
            Q_cf = Q_wit[r * m :].reshape(n - r, r, 17)

            Q_B = np.zeros((n - r, r, 17), dtype=np.uint8)
            for a in range(r):
                Q_B[:, a, :] = np.bitwise_xor.reduce(
                    gf2_136_mul_batch(m_quad, Q_beta[None, a, :, :]), axis=1
                )
            quad_sum = np.bitwise_xor.reduce(gf2_136_mul_batch(Q_cf, Q_B).reshape(-1, 17), axis=0)
            lin_sum = np.bitwise_xor.reduce(gf2_136_mul_batch(l_lin, Q_beta).reshape(-1, 17), axis=0)

        if p.pad_zero_bits > 0:
            lin_sum = lin_sum ^ np.bitwise_xor.reduce(gf2_136_mul_batch(chi_pad, Q_pad), axis=0)

        y_delta = gf2_136_mul_one(Y_chi, delta_17)
        B_rel = quad_sum ^ gf2_136_mul_one(delta_17, lin_sum ^ y_delta)

        Q_star = tag_bits136_to_field(Q_qs)
        A1_arr = np.frombuffer(A1_tilde, dtype=np.uint8)
        A0_tilde_hat = Q_star ^ B_rel ^ gf2_136_mul_one(A1_arr, delta_17)

        h_v_hat = _shake256(b"InkPool-RV-Hv|" + v_tilde_chk_hat.tobytes() + A0_tilde_hat.tobytes(), 32)
        c_2_hat = _shake256(b"InkPool-RV-Ch2|" + h_1 + u_tilde + A1_tilde + h_v_hat, 32)
        return hmac.compare_digest(c_2, c_2_hat)

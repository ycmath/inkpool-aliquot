"""
InkPool-Sign: Structure-Free, Zero-Extraction Source-Reservoir Resynthesis Digital Signature.

Eliminates ALL cyclic/quasi-cyclic ring structures (x^r - 1, x^n + 1) and ALL quasi-cyclic
DOOM sqrt(r) penalties by operating over a purely unstructured random binary parity-check
matrix H = [I_m | A] in F_2^{m x n} (m = n/2) near the Gilbert-Varshamov density optimum.

Properties (synchronized with `theory/parameter_ledger.json`):
  - Zero cyclic/cyclotomic rings; zero algebraic trapdoors; zero rejection-sampling aborts.
  - Perfect Honest-Verifier Zero-Knowledge (Delta_SD = 0, zero multi-query subspace/regression leakage).
  - Exact 3-Special Soundness & O_Abelian + O_SVP immunity (Theorem 5.7: sqrt(w) >> 2).
  - Supports BOTH:
      1. `mode="3pass"`: seed_y1-compressed 3-pass Stern (tau = 219 -> soundness 2^-128.11,
         pk = 128 B, avg sig = 43,280 B for `InkPool-Sign-128`).
      2. `mode="paired"`: Paired 2-Instance Stern (tau_pair = 128 -> exact soundness 2^-128.00,
         pk = 128 B, CONSTANT fixed-length sig = 41,024 B for `InkPool-Sign-128-Paired`).
  - Hedged deterministic signing (RFC 6979 / FIPS 204 style).
"""

from __future__ import annotations

import hashlib
import hmac
import os
from dataclasses import dataclass
from typing import Literal

import numpy as np


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


def floyd_sample_bits_packed(domain: bytes, seed: bytes, n_total: int, weight: int) -> bytes:
    """
    Robert Floyd's fixed-pass exact-weight bitset sampler (matches `inkpool_rs` bit-for-bit!).
    Returns packed little-endian bytes of length ceil(n_total / 8).
    """
    raw = _shake256(domain + seed, 8 * weight)
    words = np.frombuffer(raw, dtype="<u8")
    start = n_total - weight
    seen: set[int] = set()
    out = bytearray((n_total + 7) // 8)
    for k in range(weight):
        i = start + k
        r_pos = (int(words[k]) * (i + 1)) >> 64
        val = i if r_pos in seen else r_pos
        seen.add(val)
        out[val >> 3] |= 1 << (val & 7)
    return bytes(out)


@dataclass(frozen=True)
class InkPoolSignParams:
    name: str
    n: int
    m: int
    w: int
    tau: int
    mode: Literal["3pass", "paired"]

    @property
    def m_bytes(self) -> int:
        return self.m // 8

    @property
    def n_bytes(self) -> int:
        return self.n // 8

    @property
    def pk_bytes(self) -> int:
        # 32B seed_H + m/8 B syndrome y
        return 32 + self.m_bytes

    @property
    def sk_bytes(self) -> int:
        # sk_master (32) + seed_x (32) + tr (64) + pk
        return 128 + self.pk_bytes

    @property
    def paired_sig_bytes(self) -> int:
        # 64B h_FS + tau * (48 + 80 + n_bytes)
        return 64 + self.tau * (128 + self.n_bytes)


INKPOOL_SIGN_TOY = InkPoolSignParams("InkPool-Sign-Toy", n=256, m=128, w=28, tau=32, mode="3pass")
INKPOOL_SIGN_TOY_PAIRED = InkPoolSignParams("InkPool-Sign-Toy-Paired", n=256, m=128, w=28, tau=20, mode="paired")
INKPOOL_SIGN_MED = InkPoolSignParams("InkPool-Sign-Med", n=768, m=384, w=80, tau=128, mode="3pass")
INKPOOL_SIGN_MED_PAIRED = InkPoolSignParams("InkPool-Sign-Med-Paired", n=768, m=384, w=80, tau=80, mode="paired")
INKPOOL_SIGN_128 = InkPoolSignParams("InkPool-Sign-128", n=1536, m=768, w=158, tau=219, mode="3pass")
INKPOOL_SIGN_128_PAIRED = InkPoolSignParams("InkPool-Sign-128-Paired", n=1536, m=768, w=158, tau=128, mode="paired")
INKPOOL_SIGN_128_CONS = InkPoolSignParams("InkPool-Sign-128-Conservative", n=1664, m=832, w=172, tau=219, mode="3pass")
INKPOOL_SIGN_128_CONS_PAIRED = InkPoolSignParams(
    "InkPool-Sign-128-Conservative-Paired", n=1664, m=832, w=172, tau=128, mode="paired"
)

INKPOOL_SIGN_SETS: dict[str, InkPoolSignParams] = {
    p.name: p
    for p in (
        INKPOOL_SIGN_TOY,
        INKPOOL_SIGN_TOY_PAIRED,
        INKPOOL_SIGN_MED,
        INKPOOL_SIGN_MED_PAIRED,
        INKPOOL_SIGN_128,
        INKPOOL_SIGN_128_PAIRED,
        INKPOOL_SIGN_128_CONS,
        INKPOOL_SIGN_128_CONS_PAIRED,
    )
}


def _expand_h_cols_u64(seed_h: bytes, m: int) -> np.ndarray:
    """
    Expand purely unstructured A in F_2^{m x m} (for H = [I_m | A]) as `m` columns
    of `m // 64` uint64 words each. Matches `inkpool_rs::inkpool_sign` bit-for-bit!
    """
    m_bytes = m // 8
    raw = _shake256(b"InkPool-Sign-H|" + seed_h, m * m_bytes)
    return np.frombuffer(raw, dtype="<u8").reshape(m, m // 64)


def _batch_syndrome_u64(vecs_packed: np.ndarray, a_cols_u64: np.ndarray, m: int) -> np.ndarray:
    """
    Compute H * v = v_left ^ (A * v_right) mod 2 for a batch of vectors `vecs_packed`
    of shape (B, n // 8) uint8 -> returns (B, m // 8) uint8.
    Uses 8-bit M4RI grouping over the columns of A for fast vectorized evaluation.
    """
    b_cnt = vecs_packed.shape[0]
    m_bytes = m // 8
    m_words = m // 64
    if b_cnt == 0:
        return np.empty((0, m_bytes), dtype=np.uint8)

    v_left = np.ascontiguousarray(vecs_packed[:, :m_bytes]).view("<u8").reshape(b_cnt, m_words).copy()
    v_right_bytes = vecs_packed[:, m_bytes:]  # (B, m_bytes)

    # 8-column M4RI tables on PUBLIC A_cols!
    for g in range(m_bytes):
        eight = a_cols_u64[8 * g : 8 * (g + 1)]  # (8, m_words)
        tab = np.zeros((256, m_words), dtype=np.uint64)
        for bit in range(8):
            step = 1 << bit
            tab[step : 2 * step] = tab[:step] ^ eight[bit]
        v_left ^= tab[v_right_bytes[:, g]]

    return v_left.astype("<u8").view(np.uint8).reshape(b_cnt, m_bytes)


def _expand_perm(seed_pi: bytes, n: int) -> np.ndarray:
    """
    Expand 16-byte `seed_pi` into uniform permutation `perm` in S_n (shape (n,) uint16)
    via 64-bit tagged sort: `(k64 & ~0xFFFF) | idx`. Matches `inkpool_rs` bit-for-bit!
    Convention: `(pi(v))[dst] = v[perm[dst]]`, `(pi^{-1}(y))[perm[dst]] = y[dst]`.
    """
    raw = _shake128(b"InkPool-Perm|" + seed_pi, 8 * n)
    keys64 = np.frombuffer(raw, dtype="<u8")
    tagged = (keys64 & np.uint64(0xFFFFFFFFFFFF0000)) | np.arange(n, dtype=np.uint64)
    return (np.sort(tagged) & np.uint64(0xFFFF)).astype(np.uint16)


def _expand_y1_packed(seed_y1: bytes, n_bytes: int) -> bytes:
    return _shake128(b"InkPool-Y1|" + seed_y1, n_bytes)


def _apply_perm_bits(vec_bits: np.ndarray, perm: np.ndarray) -> np.ndarray:
    """Compute pi(v) where (pi(v))[dst] = v[perm[dst]]."""
    return vec_bits[perm]


def _apply_inv_perm_bits(y1_bits: np.ndarray, perm: np.ndarray) -> np.ndarray:
    """Compute u = pi^{-1}(y1) where u[perm[dst]] = y1[dst]."""
    out = np.empty_like(y1_bits)
    out[perm] = y1_bits
    return out


def _com0(inst_idx: int, rho0: bytes, seed_pi: bytes, hu_bytes: bytes) -> bytes:
    return _shake256(b"InkPool-C0|" + inst_idx.to_bytes(2, "little") + rho0 + seed_pi + hu_bytes, 32)


def _com1(inst_idx: int, rho1: bytes, y1_bytes: bytes) -> bytes:
    return _shake256(b"InkPool-C1|" + inst_idx.to_bytes(2, "little") + rho1 + y1_bytes, 32)


def _com2(inst_idx: int, rho2: bytes, y1_xor_px_bytes: bytes) -> bytes:
    return _shake256(b"InkPool-C2|" + inst_idx.to_bytes(2, "little") + rho2 + y1_xor_px_bytes, 32)


def _expand_challenges_3pass(h_fs: bytes, tau: int) -> list[int]:
    raw = _shake256(b"InkPool-Ch3|" + h_fs, tau * 2 + 64)
    out: list[int] = []
    pos = 0
    ctr = 0
    while len(out) < tau:
        if pos >= len(raw):
            ctr += 1
            raw = _shake256(b"InkPool-Ch3|" + h_fs + ctr.to_bytes(2, "little"), 128)
            pos = 0
        b = raw[pos]
        pos += 1
        if b < 252:
            out.append(b % 3)
    return out


def _expand_challenges_paired(h_fs: bytes, tau_pair: int) -> list[tuple[int, int]]:
    """Expand tau_pair uniform challenges (k_star in {0,1}, b_ch in {1,2}) with zero rejection."""
    raw = _shake256(b"InkPool-ChPair|" + h_fs, tau_pair)
    return [(b & 1, 1 + ((b >> 1) & 1)) for b in raw]


class InkPoolSign:
    """
    Structure-Free Binary Syndrome Reservoir ZK Digital Signature (`InkPool-Sign`).
    """

    def __init__(self, params: InkPoolSignParams | str = INKPOOL_SIGN_128_PAIRED) -> None:
        if isinstance(params, str):
            params = INKPOOL_SIGN_SETS[params]
        if params.n != 2 * params.m or params.m % 64 != 0:
            raise ValueError("InkPoolSign requires n = 2*m and 64 | m.")
        self.params = params

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"InkPool-Sign-Seed|" + seed, 32)
        exp = _shake256(b"InkPool-Sign-KG|" + raw, 96)
        seed_h, seed_x, sk_master = exp[0:32], exp[32:64], exp[64:96]

        a_cols = _expand_h_cols_u64(seed_h, p.m)
        x_bytes = floyd_sample_bits_packed(b"InkPool-Sign-x|", seed_x, p.n, p.w)
        x_arr = np.frombuffer(x_bytes, dtype=np.uint8)[None, :]
        y_bytes = _batch_syndrome_u64(x_arr, a_cols, p.m)[0].tobytes()

        pk = seed_h + y_bytes
        tr = _shake256(b"InkPool-Sign-PK|" + pk, 64)
        sk = sk_master + seed_x + tr + pk
        return pk, sk

    def sign(self, sk: bytes, message: bytes, opt_rand: bytes | None = None) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}.")
        sk_master = sk[0:32]
        seed_x = sk[32:64]
        tr = sk[64:128]
        pk = sk[128:]
        seed_h = pk[:32]

        rnd = os.urandom(32) if opt_rand is None else opt_rand
        if len(rnd) != 32:
            raise ValueError("opt_rand must be 32 bytes.")
        rho_master = _shake256(b"InkPool-Rand|" + sk_master + tr + message + rnd, 64)

        a_cols = _expand_h_cols_u64(seed_h, p.m)
        x_bytes = floyd_sample_bits_packed(b"InkPool-Sign-x|", seed_x, p.n, p.w)
        x_u8 = np.frombuffer(x_bytes, dtype=np.uint8)
        x_bits = np.unpackbits(x_u8, bitorder="little")[: p.n]

        n_inst = p.tau if p.mode == "3pass" else 2 * p.tau
        seed_j_list: list[bytes] = []
        seed_pi_list: list[bytes] = []
        seed_y1_list: list[bytes] = []
        rho0_list: list[bytes] = []
        rho1_list: list[bytes] = []
        rho2_list: list[bytes] = []
        u_packed = np.empty((n_inst, p.n_bytes), dtype=np.uint8)
        v_packed_list: list[bytes] = []
        x_tilde_list: list[bytes] = []
        y1_bytes_list: list[bytes] = []
        y1_xor_px_list: list[bytes] = []

        for idx in range(n_inst):
            idx_b = idx.to_bytes(2, "little")
            sj = _shake256(b"InkPool-RndSeed|" + rho_master + idx_b, 16)
            r2 = _shake256(b"InkPool-Salt2|" + rho_master + idx_b, 16)
            exp_j = _shake128(b"InkPool-Expand|" + sj, 64)
            spi, sy1, r0, r1 = exp_j[0:16], exp_j[16:32], exp_j[32:48], exp_j[48:64]

            perm = _expand_perm(spi, p.n)
            y1_b = _expand_y1_packed(sy1, p.n_bytes)
            y1_bits = np.unpackbits(np.frombuffer(y1_b, dtype=np.uint8), bitorder="little")[: p.n]
            u_bits = _apply_inv_perm_bits(y1_bits, perm)
            u_b = np.packbits(u_bits, bitorder="little")
            u_packed[idx] = u_b
            v_b = (u_b ^ x_u8).tobytes()

            px_bits = _apply_perm_bits(x_bits, perm)
            px_b = np.packbits(px_bits, bitorder="little").tobytes()
            y1_px_b = np.packbits(y1_bits ^ px_bits, bitorder="little").tobytes()

            seed_j_list.append(sj)
            seed_pi_list.append(spi)
            seed_y1_list.append(sy1)
            rho0_list.append(r0)
            rho1_list.append(r1)
            rho2_list.append(r2)
            v_packed_list.append(v_b)
            x_tilde_list.append(px_b)
            y1_bytes_list.append(y1_b)
            y1_xor_px_list.append(y1_px_b)

        hu_mat = _batch_syndrome_u64(u_packed, a_cols, p.m)

        c0_list: list[bytes] = []
        c1_list: list[bytes] = []
        c2_list: list[bytes] = []
        com_chunks = [b"InkPool-Com|"]
        for idx in range(n_inst):
            c0 = _com0(idx, rho0_list[idx], seed_pi_list[idx], hu_mat[idx].tobytes())
            c1 = _com1(idx, rho1_list[idx], y1_bytes_list[idx])
            c2 = _com2(idx, rho2_list[idx], y1_xor_px_list[idx])
            c0_list.append(c0)
            c1_list.append(c1)
            c2_list.append(c2)
            com_chunks.append(c0)
            com_chunks.append(c1)
            com_chunks.append(c2)

        root_r = _shake256(b"".join(com_chunks), 64)
        h_fs = _shake256(b"InkPool-Sign-FS|" + tr + message + root_r, 64)

        def _open_inst(idx: int, ch: int) -> bytes:
            if ch == 0:
                return seed_j_list[idx] + c2_list[idx]  # 48B
            if ch == 1:
                return (
                    seed_pi_list[idx]
                    + rho0_list[idx]
                    + rho2_list[idx]
                    + v_packed_list[idx]
                    + c1_list[idx]
                )  # 80 + n_bytes
            return (
                seed_y1_list[idx]
                + rho1_list[idx]
                + rho2_list[idx]
                + x_tilde_list[idx]
                + c0_list[idx]
            )  # 80 + n_bytes

        sig_parts = [h_fs]
        if p.mode == "3pass":
            ch_list = _expand_challenges_3pass(h_fs, p.tau)
            for j, ch in enumerate(ch_list):
                sig_parts.append(_open_inst(j, ch))
        else:
            ch_pairs = _expand_challenges_paired(h_fs, p.tau)
            for j, (k_star, b_ch) in enumerate(ch_pairs):
                inst_zero = 2 * j + (1 - k_star)
                inst_main = 2 * j + k_star
                sig_parts.append(_open_inst(inst_zero, 0))
                sig_parts.append(_open_inst(inst_main, b_ch))
        return b"".join(sig_parts)

    def verify(self, pk: bytes, message: bytes, signature: bytes) -> bool:
        p = self.params
        if len(pk) != p.pk_bytes or len(signature) < 64:
            return False
        seed_h = pk[:32]
        y_u8 = np.frombuffer(pk[32:], dtype=np.uint8)
        tr = _shake256(b"InkPool-Sign-PK|" + pk, 64)

        h_fs = signature[:64]
        body = signature[64:]

        # Determine exact instance challenge plan & validate exact signature byte length
        plan: list[tuple[int, int]] = []  # (inst_idx, ch) in wire order
        if p.mode == "3pass":
            ch_list = _expand_challenges_3pass(h_fs, p.tau)
            expected_len = sum(48 if ch == 0 else (80 + p.n_bytes) for ch in ch_list)
            if len(body) != expected_len:
                return False
            for j, ch in enumerate(ch_list):
                plan.append((j, ch))
            n_inst = p.tau
        else:
            if len(signature) != p.paired_sig_bytes:
                return False
            ch_pairs = _expand_challenges_paired(h_fs, p.tau)
            for j, (k_star, b_ch) in enumerate(ch_pairs):
                plan.append((2 * j + (1 - k_star), 0))
                plan.append((2 * j + k_star, b_ch))
            n_inst = 2 * p.tau

        a_cols = _expand_h_cols_u64(seed_h, p.m)

        # Parse responses & collect batch syndrome vectors (for ch=0 and ch=1)
        c0_rec: list[bytes | None] = [None] * n_inst
        c1_rec: list[bytes | None] = [None] * n_inst
        c2_rec: list[bytes | None] = [None] * n_inst

        syn_vecs: list[np.ndarray] = []
        syn_meta: list[tuple[int, int, bytes, bytes]] = []  # (inst_idx, ch, rho0, seed_pi)

        offset = 0
        for idx, ch in plan:
            if ch == 0:
                sj = body[offset : offset + 16]
                c2 = body[offset + 16 : offset + 48]
                offset += 48
                exp_j = _shake128(b"InkPool-Expand|" + sj, 64)
                spi, sy1, r0, r1 = exp_j[0:16], exp_j[16:32], exp_j[32:48], exp_j[48:64]
                perm = _expand_perm(spi, p.n)
                y1_b = _expand_y1_packed(sy1, p.n_bytes)
                y1_bits = np.unpackbits(np.frombuffer(y1_b, dtype=np.uint8), bitorder="little")[: p.n]
                u_u8 = np.packbits(_apply_inv_perm_bits(y1_bits, perm), bitorder="little")
                syn_vecs.append(u_u8)
                syn_meta.append((idx, 0, r0, spi))
                c1_rec[idx] = _com1(idx, r1, y1_b)
                c2_rec[idx] = c2
            elif ch == 1:
                spi = body[offset : offset + 16]
                r0 = body[offset + 16 : offset + 32]
                r2 = body[offset + 32 : offset + 48]
                v_b = body[offset + 48 : offset + 48 + p.n_bytes]
                c1 = body[offset + 48 + p.n_bytes : offset + 80 + p.n_bytes]
                offset += 80 + p.n_bytes
                perm = _expand_perm(spi, p.n)
                v_u8 = np.frombuffer(v_b, dtype=np.uint8)
                v_bits = np.unpackbits(v_u8, bitorder="little")[: p.n]
                pv_b = np.packbits(_apply_perm_bits(v_bits, perm), bitorder="little").tobytes()
                syn_vecs.append(v_u8)
                syn_meta.append((idx, 1, r0, spi))
                c1_rec[idx] = c1
                c2_rec[idx] = _com2(idx, r2, pv_b)
            else:
                sy1 = body[offset : offset + 16]
                r1 = body[offset + 16 : offset + 32]
                r2 = body[offset + 32 : offset + 48]
                xt_b = body[offset + 48 : offset + 48 + p.n_bytes]
                c0 = body[offset + 48 + p.n_bytes : offset + 80 + p.n_bytes]
                offset += 80 + p.n_bytes
                # Strict exact Hamming weight check wt_H(x_tilde) == w
                xt_u8 = np.frombuffer(xt_b, dtype=np.uint8)
                wt = int(np.unpackbits(xt_u8, bitorder="little")[: p.n].sum())
                if wt != p.w:
                    return False
                y1_b = _expand_y1_packed(sy1, p.n_bytes)
                y1_u8 = np.frombuffer(y1_b, dtype=np.uint8)
                y1_xor_xt = (y1_u8 ^ xt_u8).tobytes()
                c0_rec[idx] = c0
                c1_rec[idx] = _com1(idx, r1, y1_b)
                c2_rec[idx] = _com2(idx, r2, y1_xor_xt)

        if syn_vecs:
            syn_mat = _batch_syndrome_u64(np.stack(syn_vecs, axis=0), a_cols, p.m)
            for k, (idx, ch, r0, spi) in enumerate(syn_meta):
                hu_u8 = syn_mat[k] if ch == 0 else (syn_mat[k] ^ y_u8)
                c0_rec[idx] = _com0(idx, r0, spi, hu_u8.tobytes())

        com_chunks = [b"InkPool-Com|"]
        for idx in range(n_inst):
            c0, c1, c2 = c0_rec[idx], c1_rec[idx], c2_rec[idx]
            if c0 is None or c1 is None or c2 is None:
                return False
            com_chunks.append(c0)
            com_chunks.append(c1)
            com_chunks.append(c2)

        root_r = _shake256(b"".join(com_chunks), 64)
        h_fs_check = _shake256(b"InkPool-Sign-FS|" + tr + message + root_r, 64)
        return hmac.compare_digest(h_fs, h_fs_check)

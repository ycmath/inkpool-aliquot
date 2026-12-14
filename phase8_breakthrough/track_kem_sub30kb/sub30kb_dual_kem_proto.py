#!/usr/bin/env python3
"""
Phase 8 Breakthrough #4: Aliquot-v8-Dual-Sub30KB (Category 1, Strictly < 30 KB, DFR = 0).

Combines three verified breakthroughs in pure Python (matching Keccak/bit-sliced invariants):
  1. 35-ary DFR = 0 LWR (`q = 2^{15}`, `p = 2^{14}`, `s = 2`, `p_v = 2^9`, `H = 432`, `5 x 5` matrix,
     exact `mod 4q` midpoint lift with `|Delta| <= 1,857 < 2q/35 = 1,872.46`):
       - `n = 944`: PK = 8,292 B, CT = 8,289 B -> 16,581 B (Primal uSVP beta = 559, 163.23 C / 148.14 Q)
       - `n = 912`: PK = 8,012 B, CT = 8,009 B -> 16,021 B (Primal uSVP beta = 536, 156.51 C / 142.04 Q)
  2. Paired Scalar Supports (`dim(F_A F_B) <= 48`) + deterministic `[7,2]` binary Gabidulin
     MRD protection on `E_2` (`16,383` nonzero matrices in `F_2^{7x8}`: `0` rank `0..5`,
     `8,001` rank `6`, `8,382` rank `7`, pinning `dim ker C_w <= 2` and eliminating `s >= 3`
     Mixed-RSL weak projections deterministically), `m = 113` (`RED = 0x2d`), `n = 32, k = 34`,
     `L_A = 8, L_B = 14`, `N = 112, K = 2, t = 55`:
       - PK = 3,874 B, CT = 7,910 B -> 11,784 B (`0` spare bits).
  3. Full-ciphertext rejection `AliquotV8Dual-Rej|` (`H_rej(z, h, c)`, `eps_ct = 0`, `+0 B` wire):
       - `Aliquot-v8-Dual-Sub30KB-944`: PK = 12,166 B, CT = 16,199 B -> **28,365 B**
       - `Aliquot-v8-Dual-Sub30KB-912`: PK = 11,886 B, CT = 15,919 B -> **27,805 B**

Also executes independent cryptanalysis (`[H | xi H]` rank-4 expanded decoding, Prop 7 &
MaxMinors screening), verifies the exact `v7` AM-GM floor (`30,221 B` at `(12, 14)`), and proves
the conditional Q128 byte-floor barrier (`D <= 34`).
"""

from __future__ import annotations

import hashlib
import hmac
import json
import math
import os
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
P3_PY = WORKSPACE_ROOT / "phase3_paradigm" / "prototype" / "python"
P4_PY = WORKSPACE_ROOT / "phase4_leap" / "prototype" / "python"
P5_AN = WORKSPACE_ROOT / "phase5_horizon" / "analysis"
P7_7E = WORKSPACE_ROOT / "phase7_breakthrough" / "track_7e_cryptanalysis"

for _path in (str(P3_PY), str(P4_PY), str(P5_AN), str(P7_7E)):
    if _path not in sys.path:
        sys.path.insert(0, _path)

import independent_estimators as ie  # noqa: E402
from aliquot_rank_kem import GF2mEngine  # noqa: E402
from aliquot_rank_kem_v4 import GabidulinCodeFast  # noqa: E402
from axis5b_kem_design import (  # noqa: E402
    _pack_fixed_bits_u32,
    _unpack_fixed_bits_u32,
    sample_fixed_histogram_l1_shell_ct_sort,
    verify_prime_irreducible_f2,
)


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _ct_select_bytes(cond_ok: bool, a: bytes, b: bytes) -> bytes:
    """Constant-time fixed-length byte selection avoiding data-dependent branches."""
    assert len(a) == len(b)
    mask = (1 if cond_ok else 0) * 0xFF
    inv = mask ^ 0xFF
    return bytes((x & mask) | (y & inv) for x, y in zip(a, b, strict=True))


# ============================================================================
# 1. 35-ARY DFR=0 LWR KEM (n in {944, 912}, 5x5 matrix, mod 4q lift)
# ============================================================================

@dataclass(frozen=True)
class AliquotLWRv8P35Params:
    name: str
    n: int
    log_q: int = 15
    log_p: int = 14
    log_pv: int = 9
    nbar_a: int = 5
    nbar_b: int = 5
    h1: int = 178
    h2: int = 73
    h3: int = 36
    radix: int = 35
    msg_bits: int = 128

    @property
    def q(self) -> int:
        return 1 << self.log_q

    @property
    def p(self) -> int:
        return 1 << self.log_p

    @property
    def p_v(self) -> int:
        return 1 << self.log_pv

    @property
    def scale_s(self) -> int:
        return 1 << (self.log_q - self.log_p)

    @property
    def s_v(self) -> int:
        return (2 * self.q) // self.p_v

    @property
    def l1_norm(self) -> int:
        return self.h1 + 2 * self.h2 + 3 * self.h3

    @property
    def l2_sq(self) -> int:
        return self.h1 + 4 * self.h2 + 9 * self.h3

    @property
    def n_symbols(self) -> int:
        return self.nbar_a * self.nbar_b

    @property
    def worst_err_bound_4q(self) -> int:
        # 4*(s-1)*H + (S_V - 1) + 2 (includes floor(2qz/35) truncation bias < 2)
        return 4 * (self.scale_s - 1) * self.l1_norm + (self.s_v - 1) + 2

    @property
    def threshold_4q(self) -> float:
        return (2.0 * self.q) / self.radix

    @property
    def b_bytes(self) -> int:
        return (self.n * self.nbar_a * self.log_p + 7) // 8

    @property
    def u_bytes(self) -> int:
        return (self.nbar_b * self.n * self.log_p + 7) // 8

    @property
    def v_bytes(self) -> int:
        return (self.nbar_b * self.nbar_a * self.log_pv + 7) // 8

    @property
    def pk_bytes(self) -> int:
        return 32 + self.b_bytes

    @property
    def ct_bytes(self) -> int:
        return self.u_bytes + self.v_bytes


LWR_V8_P35_944 = AliquotLWRv8P35Params(name="Aliquot-LWR-v8-P35-944", n=944)
LWR_V8_P35_912 = AliquotLWRv8P35Params(name="Aliquot-LWR-v8-P35-912", n=912)


class AliquotLWRv8P35KEM:
    """35-ary DFR=0 Unstructured Matrix-LWR PKE with canonical fixed-schedule radix-35 encoding."""

    def __init__(self, params: AliquotLWRv8P35Params) -> None:
        assert params.n_symbols * math.log2(params.radix) >= params.msg_bits
        assert params.worst_err_bound_4q < params.threshold_4q
        self.params = params

    def _expand_matrix_a(self, seed_a: bytes) -> np.ndarray:
        p = self.params
        row_bytes = (p.n * p.log_q + 7) // 8
        a_mat = np.empty((p.n, p.n), dtype=np.int64)
        mask_q = p.q - 1
        for i in range(p.n):
            raw = _shake256(b"AliquotLWRv8P35-A|" + seed_a + i.to_bytes(2, "little"), row_bytes)
            big = int.from_bytes(raw, "little")
            a_mat[i] = [(big >> (j * p.log_q)) & mask_q for j in range(p.n)]
        return a_mat

    def _sample_s(self, seed_s: bytes) -> np.ndarray:
        p = self.params
        s_mat = np.empty((p.n, p.nbar_a), dtype=np.int64)
        for j in range(p.nbar_a):
            s_mat[:, j] = sample_fixed_histogram_l1_shell_ct_sort(
                b"AliquotLWRv8P35-S|", seed_s + j.to_bytes(2, "little"), p.n, p.h1, p.h2, p.h3
            )
        return s_mat

    def _sample_r(self, theta: bytes) -> np.ndarray:
        p = self.params
        r_mat = np.empty((p.nbar_b, p.n), dtype=np.int64)
        for i in range(p.nbar_b):
            r_mat[i, :] = sample_fixed_histogram_l1_shell_ct_sort(
                b"AliquotLWRv8P35-R|", theta + i.to_bytes(2, "little"), p.n, p.h1, p.h2, p.h3
            )
        return r_mat

    def encode_m16_to_digits(self, m16: bytes) -> np.ndarray:
        p = self.params
        assert len(m16) == 16
        val = int.from_bytes(m16, "little")
        digits = np.empty(p.n_symbols, dtype=np.int64)
        for idx in range(p.n_symbols):
            val, rem = divmod(val, p.radix)
            digits[idx] = rem
        assert val == 0
        return digits.reshape(p.nbar_b, p.nbar_a)

    def decode_digits_to_m16(self, digits: np.ndarray) -> tuple[bytes, bool]:
        p = self.params
        flat = digits.reshape(p.n_symbols)
        val = 0
        canon_ok = True
        for idx in range(p.n_symbols - 1, -1, -1):
            d = int(flat[idx])
            if not (0 <= d < p.radix):
                canon_ok = False
                d = 0
            val = val * p.radix + d
        canon_ok = canon_ok and (val < (1 << p.msg_bits))
        m_masked = val & ((1 << p.msg_bits) - 1)
        return m_masked.to_bytes(16, "little"), canon_ok

    def pke_keygen(self, seed_a: bytes, seed_s: bytes) -> bytes:
        p = self.params
        a_mat = self._expand_matrix_a(seed_a)
        s_mat = self._sample_s(seed_s)
        shift_s = p.log_q - p.log_p
        as_mod_q = (a_mat @ s_mat) & (p.q - 1)
        b_mat = as_mod_q >> shift_s
        pk = seed_a + _pack_fixed_bits_u32(b_mat, p.log_p)
        assert len(pk) == p.pk_bytes
        return pk

    def pke_encrypt(self, pk: bytes, m16: bytes, theta: bytes) -> bytes:
        p = self.params
        seed_a = pk[:32]
        b_mat = _unpack_fixed_bits_u32(pk[32:], p.log_p, (p.n, p.nbar_a))
        a_mat = self._expand_matrix_a(seed_a)
        r_mat = self._sample_r(theta)

        shift_s = p.log_q - p.log_p
        ra_mod_q = (r_mat @ a_mat) & (p.q - 1)
        u_mat = ra_mod_q >> shift_s

        rb_prod = r_mat @ b_mat
        c_r = np.sum(r_mat, axis=1, keepdims=True)
        mask_2q = (2 * p.q) - 1
        w_2q = (2 * p.scale_s * rb_prod + (p.scale_s - 1) * c_r) & mask_2q

        z_mat = self.encode_m16_to_digits(m16)
        msg_step_2q = (2 * p.q * z_mat) // p.radix
        w_enc_2q = (w_2q + msg_step_2q) & mask_2q
        shift_sv = (p.log_q + 1) - p.log_pv
        v_mat = w_enc_2q >> shift_sv

        ct = _pack_fixed_bits_u32(u_mat, p.log_p) + _pack_fixed_bits_u32(v_mat, p.log_pv)
        assert len(ct) == p.ct_bytes
        return ct

    def pke_decrypt(self, seed_s: bytes, ct: bytes) -> tuple[bytes, bool]:
        p = self.params
        u_mat = _unpack_fixed_bits_u32(ct[: p.u_bytes], p.log_p, (p.nbar_b, p.n))
        v_mat = _unpack_fixed_bits_u32(ct[p.u_bytes :], p.log_pv, (p.nbar_b, p.nbar_a))
        s_mat = self._sample_s(seed_s)

        us_prod = u_mat @ s_mat
        c_s = np.sum(s_mat, axis=0, keepdims=True)
        mask_2q = (2 * p.q) - 1
        u_2q = (2 * p.scale_s * us_prod + (p.scale_s - 1) * c_s) & mask_2q

        mask_4q = (4 * p.q) - 1
        d_4q = (2 * p.s_v * v_mat + (p.s_v - 1) - 2 * u_2q) & mask_4q
        z_hat = ((d_4q * p.radix + 2 * p.q) // (4 * p.q)) % p.radix
        return self.decode_digits_to_m16(z_hat)


# ============================================================================
# 2. DETERMINISTIC [7,2] BINARY GABIDULIN MRD CODE FOR E_2 + PAIRED SUPPORTS
# ============================================================================

def _gf2_mat_rank_rows(rows: list[int]) -> int:
    pivs: dict[int, int] = {}
    for row in rows:
        v = row
        while v:
            msb = v.bit_length() - 1
            piv = pivs.get(msb)
            if piv is None:
                pivs[msb] = v
                break
            v ^= piv
    return len(pivs)


def _gf2_sample_invertible_matrix(tag: bytes, seed: bytes, dim: int) -> list[int]:
    """Deterministically sample M in GL_{dim}(F_2) with constant-candidate rank check + fallback."""
    rows: list[int] | None = None
    for ctr in range(32):
        raw = _shake256(tag + seed + bytes([ctr]), dim * ((dim + 7) // 8))
        step = (dim + 7) // 8
        mask = (1 << dim) - 1
        cand = [int.from_bytes(raw[r_i * step : (r_i + 1) * step], "little") & mask for r_i in range(dim)]
        if _gf2_mat_rank_rows(cand) == dim and rows is None:
            rows = cand
    if rows is None:
        rows = [1 << i for i in range(dim)]
    return rows


def _gf2_mul_7x8(m_left: list[int], mat7x8: list[int], m_right: list[int]) -> list[int]:
    """Compute M_L (7x7) * C (7x8) * M_R (8x8) over F_2."""
    # First C * M_R: rows 7 of 8 bits -> new row i has col c bit = parity(C[i] & col_c(M_R))
    right_cols = [0] * 8
    for r_i in range(8):
        row_r = m_right[r_i]
        for c_j in range(8):
            if (row_r >> c_j) & 1:
                right_cols[c_j] |= 1 << r_i
    cm = []
    for i in range(7):
        v = 0
        row_c = mat7x8[i]
        for c_j in range(8):
            if (row_c & right_cols[c_j]).bit_count() & 1:
                v |= 1 << c_j
        cm.append(v)
    out = []
    for i in range(7):
        ml_row = m_left[i]
        acc = 0
        for k in range(7):
            if (ml_row >> k) & 1:
                acc ^= cm[k]
        out.append(acc)
    return out


class BinaryGabidulinMRDE2:
    """
    14-dimensional binary MRD subcode C in F_2^{7 x 8} from the transpose of a [7,2]
    Gabidulin code over GF(2^8): f_{u,v}(z) = u*z + v*z^2 with u in F_2^8, v in F_2^6.
    Every nonzero matrix C_w in C satisfies rk_2(C_w) >= 6 => dim ker(C_w) <= 2.
    """

    def __init__(self, poly_mod: int = 0x11D) -> None:
        self.poly_mod = poly_mod
        self.basis_mats: list[list[int]] = self._build_basis(poly_mod)

    @staticmethod
    def _gf256_mul(a: int, b: int, poly_mod: int) -> int:
        res = 0
        for _ in range(8):
            if b & 1:
                res ^= a
            b >>= 1
            hi = a & 0x80
            a = (a << 1) & 0xFF
            if hi:
                a ^= poly_mod & 0xFF
        return res

    @classmethod
    def _build_basis(cls, poly_mod: int) -> list[list[int]]:
        pts = [1 << j for j in range(7)]
        pts_sq = [cls._gf256_mul(z, z, poly_mod) for z in pts]
        basis: list[list[int]] = []
        for u_bit in range(8):
            u = 1 << u_bit
            basis.append([cls._gf256_mul(u, z, poly_mod) for z in pts])
        for v_bit in range(6):
            v = 1 << v_bit
            basis.append([cls._gf256_mul(v, z2, poly_mod) for z2 in pts_sq])
        return basis

    def exhaustive_rank_audit(self) -> dict[str, Any]:
        """Enumerate all 2^{14} - 1 = 16,383 nonzero matrices in C and verify all 7 bit-planes."""
        mats: list[list[int]] = [[0] * 7 for _ in range(1 << 14)]
        rank_hist = dict.fromkeys(range(8), 0)
        for b_idx in range(14):
            step = 1 << b_idx
            bm = self.basis_mats[b_idx]
            for prev in range(step):
                m_new = [mats[prev][k] ^ bm[k] for k in range(7)]
                mats[step + prev] = m_new
                rk = _gf2_mat_rank_rows(m_new)
                rank_hist[rk] += 1

        # Verify that the 7 flattened 14x8 (112-bit) coordinate planes have full rank 7
        flat_planes: list[int] = []
        plane_ranks: list[int] = []
        for p_idx in range(7):
            plane_rows = [self.basis_mats[i][p_idx] for i in range(14)]
            plane_ranks.append(_gf2_mat_rank_rows(plane_rows))
            flat_val = 0
            for i in range(14):
                flat_val |= self.basis_mats[i][p_idx] << (8 * i)
            flat_planes.append(flat_val)
        flattened_rank = _gf2_mat_rank_rows(flat_planes)
        assert sum(rank_hist.values()) == 16383
        assert sum(rank_hist[r] for r in range(6)) == 0
        assert rank_hist[6] == 8001 and rank_hist[7] == 8382
        assert flattened_rank == 7 and all(rk == 8 for rk in plane_ranks)
        return {
            "poly_mod": hex(self.poly_mod),
            "nonzero_codewords": 16383,
            "rank_histogram": rank_hist,
            "min_rank_distance": 6,
            "max_kernel_dim": 2,
            "flattened_7x112_plane_rank": flattened_rank,
            "plane_ranks_14x8": plane_ranks,
        }

    def sample_e2_planes(self, seed_e2: bytes) -> tuple[np.ndarray, list[list[int]]]:
        """Sample randomized basis M_L * G_i * M_R -> bit-planes (d_2=7, L_B=14, L_A=8)."""
        m_left = _gf2_sample_invertible_matrix(b"MRD-E2-ML|", seed_e2, 7)
        m_right = _gf2_sample_invertible_matrix(b"MRD-E2-MR|", seed_e2, 8)
        rand_basis = [_gf2_mul_7x8(m_left, bm, m_right) for bm in self.basis_mats]
        planes = np.zeros((7, 14, 8), dtype=np.uint8)
        for w_idx, mat7x8 in enumerate(rand_basis):
            for p_idx in range(7):
                row_val = mat7x8[p_idx]
                for c_idx in range(8):
                    planes[p_idx, w_idx, c_idx] = (row_val >> c_idx) & 1
        return planes, rand_basis


# ============================================================================
# 3. PAIRED SCALAR SUPPORTS + MRD-PROTECTED RANK KEM (m=113, 11,784 B)
# ============================================================================

@dataclass(frozen=True)
class AliquotRankv8MRD2Params:
    name: str
    m: int
    poly_lo: int
    n: int
    k: int
    d_a: int
    d_b: int
    d_2: int
    l_a: int
    l_b: int
    k_gab: int = 2
    msg_bits: int = 128

    @property
    def n_gab(self) -> int:
        return self.l_a * self.l_b

    @property
    def t_gab(self) -> int:
        return (self.n_gab - self.k_gab) // 2

    @property
    def prod_bound(self) -> int:
        # Paired scalar supports: dim(F_A F_B) <= 3 * (d_A/2) * (d_B/2) = 48
        return 3 * (self.d_a // 2) * (self.d_b // 2)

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
    def ct_bytes(self) -> int:
        return self.u_bytes + self.v_bytes


RANK_V8_MRD2_113 = AliquotRankv8MRD2Params(
    name="Aliquot-Rank-v8-MRD2-113",
    m=113,
    poly_lo=0x2D,
    n=32,
    k=34,
    d_a=8,
    d_b=8,
    d_2=7,
    l_a=8,
    l_b=14,
)

RANK_V8_PAIRED_127 = AliquotRankv8MRD2Params(
    name="Aliquot-Rank-v8-Paired-127",
    m=127,
    poly_lo=0x03,
    n=32,
    k=33,
    d_a=8,
    d_b=8,
    d_2=11,
    l_a=10,
    l_b=12,
)


class AliquotRankv8MRD2KEM:
    """
    Phase 8 Sub-30KB Rank PKE combining Paired Scalar Supports (dim(F_A F_B) <= 48)
    and deterministic [7,2] binary Gabidulin MRD protection on E_2 (11,784 B total).
    """

    def __init__(self, params: AliquotRankv8MRD2Params = RANK_V8_MRD2_113) -> None:
        assert verify_prime_irreducible_f2(params.m, params.poly_lo)
        assert params.n_gab <= params.m
        assert params.prod_bound + params.d_2 <= params.t_gab
        assert (params.n_gab - params.k_gab + 1) > 2 * params.t_gab
        self.params = params
        self.field = GF2mEngine(params.m, poly_lo=params.poly_lo)
        self.gab = GabidulinCodeFast(self.field, params.n_gab, params.k_gab)
        self.mrd_e2 = BinaryGabidulinMRDE2(poly_mod=0x11D) if params.d_2 == 7 else None
        # Public full-degree scalar xi = X (minimal degree 1 -> linear span across paired scalars)
        self.xi = 2

    def _f2_basis_rank(self, elems: list[int]) -> int:
        return _gf2_mat_rank_rows(elems)

    def _sample_paired_support(self, tag: bytes, seed: bytes, dim: int) -> list[int]:
        """
        Deterministically sample F = span_2{s_1..s_{dim/2}, xi*s_1..xi*s_{dim/2}}
        evaluating two candidate families without secret-dependent timing loops.
        """
        half = dim // 2
        n_bytes = self.field.n_bytes
        selected: list[int] | None = None
        for cand in range(4):
            raw = _shake256(tag + seed + bytes([cand]), half * n_bytes)
            s_vec = [
                int.from_bytes(raw[i * n_bytes : (i + 1) * n_bytes], "little") & self.field.mask
                for i in range(half)
            ]
            basis = s_vec + [self.field.mul(self.xi, v) for v in s_vec]
            if self._f2_basis_rank(basis) == dim and selected is None:
                selected = basis
        if selected is None:
            # Deterministic valid fallback span {X^0..X^{half-1}, xi*X^0..xi*X^{half-1}}? Note X^{0..3}, X^{4..7}:
            fallback = [1 << (2 * i) for i in range(half)]
            selected = fallback + [self.field.mul(self.xi, v) for v in fallback]
        return selected

    def _sample_unrestricted_f2(self, tag: bytes, seed: bytes, dim: int) -> list[int]:
        n_bytes = self.field.n_bytes
        selected: list[int] | None = None
        for cand in range(4):
            raw = _shake256(tag + seed + bytes([cand]), dim * n_bytes)
            basis = [
                int.from_bytes(raw[i * n_bytes : (i + 1) * n_bytes], "little") & self.field.mask
                for i in range(dim)
            ]
            if self._f2_basis_rank(basis) == dim and selected is None:
                selected = basis
        if selected is None:
            selected = [1 << i for i in range(dim)]
        return selected

    def _expand_matrix_a(self, seed_a: bytes) -> list[list[int]]:
        p = self.params
        n_bytes = self.field.n_bytes
        a_mat: list[list[int]] = []
        for r_i in range(p.k):
            raw = _shake256(b"AliquotRankv8-MatA|" + seed_a + r_i.to_bytes(2, "little"), p.n * n_bytes)
            row = [
                int.from_bytes(raw[c * n_bytes : (c + 1) * n_bytes], "little") & self.field.mask
                for c in range(p.n)
            ]
            a_mat.append(row)
        return a_mat

    @staticmethod
    def _unpack_planes(tag: bytes, seed: bytes, shape: tuple[int, int, int]) -> np.ndarray:
        d0, d1, d2 = shape
        total_bits = d0 * d1 * d2
        raw = _shake256(tag + seed, (total_bits + 7) // 8)
        bits = np.unpackbits(np.frombuffer(raw, dtype=np.uint8), bitorder="little")[:total_bits]
        return bits.reshape(shape)

    def _sample_alice_secrets(self, seed_alice: bytes) -> tuple[list[int], np.ndarray, np.ndarray]:
        p = self.params
        basis_a = self._sample_paired_support(b"AliquotRankv8-FA|", seed_alice, p.d_a)
        x_planes = self._unpack_planes(b"AliquotRankv8-X|", seed_alice, (p.d_a, p.n, p.l_a))
        ea_planes = self._unpack_planes(b"AliquotRankv8-EA|", seed_alice, (p.d_a, p.k, p.l_a))
        return basis_a, x_planes, ea_planes

    def _sample_bob_secrets(self, coins: bytes) -> tuple[list[int], list[int], np.ndarray, np.ndarray, np.ndarray]:
        p = self.params
        basis_b = self._sample_paired_support(b"AliquotRankv8-FB|", coins, p.d_b)
        basis_f2 = self._sample_unrestricted_f2(b"AliquotRankv8-F2|", coins, p.d_2)
        r_planes = self._unpack_planes(b"AliquotRankv8-R|", coins, (p.d_b, p.l_b, p.k))
        e1_planes = self._unpack_planes(b"AliquotRankv8-E1|", coins, (p.d_b, p.l_b, p.n))
        if self.mrd_e2 is not None:
            e2_planes, _ = self.mrd_e2.sample_e2_planes(coins)
        else:
            e2_planes = self._unpack_planes(b"AliquotRankv8-E2|", coins, (p.d_2, p.l_b, p.l_a))
        return basis_b, basis_f2, r_planes, e1_planes, e2_planes

    def _mat_mul_right_subspace(
        self, left_mat: list[list[int]], basis: list[int], right_planes: np.ndarray, add_planes: np.ndarray
    ) -> list[list[int]]:
        f = self.field
        rows, mid, cols = len(left_mat), len(left_mat[0]), right_planes.shape[2]
        out = [[0] * cols for _ in range(rows)]
        for j, bj in enumerate(basis):
            rp = right_planes[j]
            ap = add_planes[j]
            for r_i in range(rows):
                l_row = left_mat[r_i]
                o_row = out[r_i]
                for c_i in range(cols):
                    acc = 1 if ap[r_i, c_i] else 0
                    for k_i in range(mid):
                        if rp[k_i, c_i]:
                            acc ^= l_row[k_i]
                    if acc:
                        o_row[c_i] ^= f.mul(acc, bj)
        return out

    def _mat_mul_left_subspace(
        self,
        basis_l: list[int],
        left_planes: np.ndarray,
        right_mat: list[list[int]],
        basis_e: list[int],
        add_planes: np.ndarray,
    ) -> list[list[int]]:
        f = self.field
        rows, mid, cols = left_planes.shape[1], left_planes.shape[2], len(right_mat[0])
        out = [[0] * cols for _ in range(rows)]
        for j, bj in enumerate(basis_l):
            lp = left_planes[j]
            for r_i in range(rows):
                o_row = out[r_i]
                for c_i in range(cols):
                    acc = 0
                    for k_i in range(mid):
                        if lp[r_i, k_i]:
                            acc ^= right_mat[k_i][c_i]
                    if acc:
                        o_row[c_i] ^= f.mul(acc, bj)
        for j, ej in enumerate(basis_e):
            ap = add_planes[j]
            for r_i in range(rows):
                for c_i in range(cols):
                    if ap[r_i, c_i]:
                        out[r_i][c_i] ^= ej
        return out

    def _decode_gab_to_m16_checked(self, syms: list[int]) -> tuple[bytes, bool]:
        p = self.params
        acc = 0
        for j, s in enumerate(syms):
            acc |= (s & self.field.mask) << (j * p.m)
        upper_ok = (acc >> p.msg_bits) == 0
        m16 = (acc & ((1 << p.msg_bits) - 1)).to_bytes(16, "little")
        return m16, upper_ok

    def pke_keygen(self, seed_a: bytes, seed_alice: bytes) -> bytes:
        p = self.params
        a_mat = self._expand_matrix_a(seed_a)
        basis_a, x_planes, ea_planes = self._sample_alice_secrets(seed_alice)
        b_mat = self._mat_mul_right_subspace(a_mat, basis_a, x_planes, ea_planes)
        b_flat = [b_mat[r_i][c_i] for r_i in range(p.k) for c_i in range(p.l_a)]
        pk = seed_a + self.field.pack_bitstream(b_flat)
        assert len(pk) == p.pk_bytes
        return pk

    def pke_encrypt(self, pk: bytes, m16: bytes, coins: bytes) -> bytes:
        p = self.params
        assert len(m16) == 16
        seed_a = pk[:32]
        b_flat = self.field.unpack_bitstream_unchecked(pk[32:], p.k * p.l_a)
        b_mat = [b_flat[r * p.l_a : (r + 1) * p.l_a] for r in range(p.k)]

        a_mat = self._expand_matrix_a(seed_a)
        basis_b, basis_f2, r_planes, e1_planes, e2_planes = self._sample_bob_secrets(coins)
        u_mat = self._mat_mul_left_subspace(basis_b, r_planes, a_mat, basis_b, e1_planes)
        v_mat = self._mat_mul_left_subspace(basis_b, r_planes, b_mat, basis_f2, e2_planes)

        val = int.from_bytes(m16, "little")
        syms = [(val >> (j * p.m)) & self.field.mask for j in range(p.k_gab)]
        gab_cw = self.gab.encode(syms)
        for r_i in range(p.l_b):
            for c_i in range(p.l_a):
                v_mat[r_i][c_i] ^= gab_cw[r_i * p.l_a + c_i]

        u_flat = [u_mat[r][c] for r in range(p.l_b) for c in range(p.n)]
        v_flat = [v_mat[r][c] for r in range(p.l_b) for c in range(p.l_a)]
        ct = self.field.pack_bitstream(u_flat) + self.field.pack_bitstream(v_flat)
        assert len(ct) == p.ct_bytes
        return ct

    def pke_decrypt(self, seed_alice: bytes, ct: bytes) -> tuple[bytes, bool]:
        p = self.params
        u_flat_opt = self.field.unpack_bitstream_checked(ct[: p.u_bytes], p.l_b * p.n)
        v_flat_opt = self.field.unpack_bitstream_checked(ct[p.u_bytes :], p.l_b * p.l_a)
        u_ok = u_flat_opt is not None
        v_ok = v_flat_opt is not None
        u_flat = u_flat_opt if u_flat_opt is not None else self.field.unpack_bitstream_unchecked(ct[: p.u_bytes], p.l_b * p.n)
        v_flat = v_flat_opt if v_flat_opt is not None else self.field.unpack_bitstream_unchecked(ct[p.u_bytes :], p.l_b * p.l_a)
        u_mat = [u_flat[r * p.n : (r + 1) * p.n] for r in range(p.l_b)]
        v_mat = [v_flat[r * p.l_a : (r + 1) * p.l_a] for r in range(p.l_b)]

        basis_a, x_planes, _ea = self._sample_alice_secrets(seed_alice)
        zeros_e = np.zeros((p.d_a, p.l_b, p.l_a), dtype=np.uint8)
        ux_mat = self._mat_mul_right_subspace(u_mat, basis_a, x_planes, zeros_e)
        diff = [v_mat[r][c] ^ ux_mat[r][c] for r in range(p.l_b) for c in range(p.l_a)]
        syms = self.gab.decode(diff)
        m16, upper_ok = self._decode_gab_to_m16_checked(syms)
        return m16, (u_ok and v_ok and upper_ok)


# ============================================================================
# 4. ALIQUOT-V8-DUAL-SUB30KB FO KEM COMBINER (H_rej(z, h, c) => eps_ct = 0)
# ============================================================================

class AliquotV8DualSub30KBKEM:
    """Dual FO KEM combining 35-ary DFR=0 LWR + Paired-Support MRD-E2 Rank + H_rej(z, h, c)."""

    def __init__(self, lwr_params: AliquotLWRv8P35Params = LWR_V8_P35_944) -> None:
        self.lwr = AliquotLWRv8P35KEM(lwr_params)
        self.rank = AliquotRankv8MRD2KEM(RANK_V8_MRD2_113)
        self.pk_bytes = lwr_params.pk_bytes + RANK_V8_MRD2_113.pk_bytes
        self.ct_bytes = lwr_params.ct_bytes + RANK_V8_MRD2_113.ct_bytes
        self.suite_tag = f"AliquotV8Dual-Sub30KB-{lwr_params.n}|".encode("ascii")

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, dict[str, bytes]]:
        s = os.urandom(32) if seed is None else seed
        exp = _shake256(b"AliquotV8Dual-KG|" + self.suite_tag + s, 160)
        seed_a1, seed_s, seed_a2, seed_alice, z_rej = (exp[i * 32 : (i + 1) * 32] for i in range(5))
        pk1 = self.lwr.pke_keygen(seed_a1, seed_s)
        pk2 = self.rank.pke_keygen(seed_a2, seed_alice)
        pk = pk1 + pk2
        h_pk = _shake256(b"AliquotV8Dual-PK|" + self.suite_tag + pk, 32)
        sk = {"seed_s": seed_s, "seed_alice": seed_alice, "z_rej": z_rej, "h_pk": h_pk, "pk": pk}
        return pk, sk

    def _split_coins_ss(self, h_pk: bytes, m16_1: bytes, m16_2: bytes) -> tuple[bytes, bytes]:
        c_raw = _shake256(b"AliquotV8Dual-Coins|" + self.suite_tag + h_pk + m16_1 + m16_2, 64)
        return c_raw[:32], c_raw[32:]

    def encaps(self, pk: bytes, eta: bytes | None = None) -> tuple[bytes, bytes]:
        assert len(pk) == self.pk_bytes
        eta_r = os.urandom(32) if eta is None else eta
        h_pk = _shake256(b"AliquotV8Dual-PK|" + self.suite_tag + pk, 32)
        m_pre = _shake256(b"AliquotV8Dual-M|" + self.suite_tag + eta_r, 32)
        m_split = _shake256(b"AliquotV8Dual-Split|" + self.suite_tag + h_pk + m_pre, 32)
        m1, m2 = m_split[:16], m_split[16:32]
        theta1, theta2 = self._split_coins_ss(h_pk, m1, m2)
        c1 = self.lwr.pke_encrypt(pk[: self.lwr.params.pk_bytes], m1, theta1)
        c2 = self.rank.pke_encrypt(pk[self.lwr.params.pk_bytes :], m2, theta2)
        ct = c1 + c2
        h_ct = _shake256(b"AliquotV8Dual-CT|" + self.suite_tag + ct, 32)
        ss = _shake256(b"AliquotV8Dual-SS|" + self.suite_tag + h_pk + m1 + m2 + h_ct, 32)
        return ct, ss

    def decaps(self, sk: dict[str, bytes], ct: bytes) -> bytes:
        h_pk = sk["h_pk"]
        # Full-ciphertext rejection binding H_rej(z, h_pk, ct) => eps_ct = 0 identically!
        k_rej = _shake256(b"AliquotV8Dual-Rej|" + self.suite_tag + sk["z_rej"] + h_pk + ct, 32)
        if len(ct) != self.ct_bytes:
            return k_rej
        c1 = ct[: self.lwr.params.ct_bytes]
        c2 = ct[self.lwr.params.ct_bytes :]
        m1, ok1 = self.lwr.pke_decrypt(sk["seed_s"], c1)
        m2, ok2 = self.rank.pke_decrypt(sk["seed_alice"], c2)
        theta1, theta2 = self._split_coins_ss(h_pk, m1, m2)
        c1_hat = self.lwr.pke_encrypt(sk["pk"][: self.lwr.params.pk_bytes], m1, theta1)
        c2_hat = self.rank.pke_encrypt(sk["pk"][self.lwr.params.pk_bytes :], m2, theta2)
        ct_hat = c1_hat + c2_hat
        reenc_ok = hmac.compare_digest(ct_hat, ct)
        h_ct = _shake256(b"AliquotV8Dual-CT|" + self.suite_tag + ct, 32)
        k_valid = _shake256(b"AliquotV8Dual-SS|" + self.suite_tag + h_pk + m1 + m2 + h_ct, 32)
        return _ct_select_bytes(ok1 and ok2 and reenc_ok, k_valid, k_rej)


# ============================================================================
# 5. INDEPENDENT VERIFICATION, CRYPTANALYSIS & ARCHITECTURAL FLOOR PROOFS
# ============================================================================

def verify_exhaustive_lwr35_dfr0() -> dict[str, Any]:
    """Verify all 35 * 3,711 = 129,885 error combinations + exact floor(2qz/35) bias."""
    q, radix = 1 << 15, 35
    max_err = 1855
    cases = 0
    for z in range(radix):
        center_z = 2 * ((2 * q * z) // radix)
        for err in range(-max_err, max_err + 1):
            val = (center_z + err) % (4 * q)
            z_hat = ((val * radix + 2 * q) // (4 * q)) % radix
            assert z_hat == z
            cases += 1
    assert cases == 35 * 3711 == 129885
    return {
        "digits": radix,
        "disturbance_interval": [-max_err, max_err],
        "cases_verified": cases,
        "threshold_2q_over_35": round((2.0 * q) / radix, 4),
        "worst_err_4q_bound": 1857,
        "dfr": 0.0,
    }


def compute_rank_v7_am_gm_floor() -> dict[str, Any]:
    """Exact enumeration proving Rank-v7-Bal-Lane4 has an unbreakable 30,221 B AM-GM wire floor."""
    m, n, k = 173, 44, 51
    best_total, best_shape = 10**9, (0, 0)
    v7_8x21 = 0
    for la in range(1, 170):
        lb = (168 + la - 1) // la
        pk = 32 + (k * la * m + 7) // 8
        ct = (lb * n * m + 7) // 8 + (lb * la * m + 7) // 8
        tot = pk + ct
        if (la, lb) == (8, 21):
            v7_8x21 = tot
        if tot < best_total:
            best_total = tot
            best_shape = (la, lb)
    assert v7_8x21 == 32470 and best_total == 30221 and best_shape == (12, 14)
    return {
        "fixed_params": {"m": m, "n": n, "k": k, "D": 83, "K": 2, "N_min": 168},
        "v7_8x21_bytes": v7_8x21,
        "am_gm_floor_bytes": best_total,
        "am_gm_optimal_shape": list(best_shape),
        "savings_vs_8x21": v7_8x21 - best_total,
        "dual_with_lwr_v6_lowpk_19888B": best_total + 19888,
    }


def verify_q128_conditional_barrier() -> dict[str, Any]:
    """Prove D <= 34 conditional byte-floor barrier for sub-30KB Q128 (<30,000 B total)."""
    # 50 symbols in 35-ary LWR-912 requires 5 x 10 shape
    lwr_50_pk = 32 + (912 * 5 * 14 + 7) // 8
    lwr_50_ct = (10 * 912 * 14 + 7) // 8 + (10 * 5 * 9 + 7) // 8
    lwr_50_tot = lwr_50_pk + lwr_50_ct
    budget_rem = 29999 - lwr_50_tot
    assert lwr_50_tot == 24029 and budget_rem == 5970

    # Check every D >= 35 with dense Gabidulin n,k >= 32, m >= N >= 70 + ceil(256/m)
    def _rank_wire(m_val: int, la: int, lb: int) -> int:
        return 32 + (32 * la * m_val + 7) // 8 + (32 * lb * m_val + 7) // 8 + (la * lb * m_val + 7) // 8

    best_ge35 = (10**9, 0, 0, 0, 0)
    min_n_ge_76 = 10**9
    min_n_le_73 = 10**9
    for n_len in range(71, 160):
        m_req = max(n_len, (256 + (n_len - 70) - 1) // (n_len - 70))
        for la in range(1, n_len + 1):
            lb = (n_len + la - 1) // la
            w = _rank_wire(m_req, la, lb)
            if w < best_ge35[0]:
                best_ge35 = (w, n_len, m_req, la, lb)
            if n_len >= 76 and w < min_n_ge_76:
                min_n_ge_76 = w
            if n_len <= 73 and w < min_n_le_73:
                min_n_le_73 = w

    assert best_ge35[0] > budget_rem
    assert min_n_ge_76 > 6054 and min_n_le_73 > 6592

    # Check rejected negative D=34 candidate (m=73, n=32, k=34, L_A=8, L_B=9, N=72, K=4, t=34)
    neg_pk = 32 + (34 * 8 * 73 + 7) // 8
    neg_ct = (9 * 32 * 73 + 7) // 8 + (9 * 8 * 73 + 7) // 8
    assert neg_pk == 2514 and neg_ct == 3285 and neg_pk + neg_ct + lwr_50_tot == 29828
    return {
        "lwr912_50sym_bytes": lwr_50_tot,
        "remaining_rank_budget_sub30kb": budget_rem,
        "barrier_max_D": 34,
        "min_wire_D_ge_35": best_ge35[0],
        "min_wire_D_ge_35_cfg": {"N": best_ge35[1], "m": best_ge35[2], "LA": best_ge35[3], "LB": best_ge35[4]},
        "min_wire_N_ge_76": min_n_ge_76,
        "min_wire_N_le_73": min_n_le_73,
        "rejected_negative_D34_m73": {"rank_pk": neg_pk, "rank_ct": neg_ct, "dual_total": 29828},
    }


def screen_alice_and_expanded_rank4(label: str, m: int, n_tot: int, k_dim: int, r: int) -> dict[str, Any]:
    """Evaluate direct & expanded [H | xi H] Alice instances via BBC+20 + Prop 7 + F_2 MaxMinors."""
    bbc = ie.estimate_rsd_all_models(label, m, n_tot, k_dim, r)["scores"]
    # Also scan Prop 7 Support-Minors (bi-degrees b <= 7) and rectangular F_2 MaxMinors
    best_p7: dict[str, float] = {"C_2.3715": 1e9, "Q_2.3715": 1e9, "C_2.0": 1e9, "Q_2.0": 1e9}
    best_cfg: tuple[str, int, int, int] | None = None
    for n_p in range(k_dim + r + 1, n_tot + 1):
        p_ext = n_p - k_dim - 1
        if p_ext < r:
            continue
        for a in range(k_dim + 1):
            n_pp = n_p - a
            k_pp = k_dim - a
            if n_pp <= k_pp + 1 or n_pp < r:
                break
            n_var0 = math.comb(n_pp, r)
            n_eq0 = m * math.comb(p_ext, r)
            if n_eq0 >= n_var0 and n_var0 > 1:
                mm = ie.f2_binary_maxminors_rect(m, n_p, k_dim, r, a, (2.3715, 2.0))["scores"]
                c237, q237 = mm["w=2.3715"]["C_rect_bits"], mm["w=2.3715"]["Q_rect_bits"]
                c20, q20 = mm["w=2.0"]["C_rect_bits"], mm["w=2.0"]["Q_rect_bits"]
                if c237 < best_p7["C_2.3715"]:
                    best_p7.update({"C_2.3715": c237, "Q_2.3715": q237, "C_2.0": c20, "Q_2.0": q20})
                    best_cfg = ("MaxMinors", n_p, a, 0)
                continue
            for b in range(1, min(r + 1, 7) + 1):
                sm = ie.syzygy_corrected_sm_counts(m, n_p, k_dim, r, a, b)
                if sm["linearizable_prop7"]:
                    mb, nb = sm["M_b_prop7"], sm["N_b_prop7"]
                    l_mb, l_nb = math.log2(mb), math.log2(nb)
                    for om, c_k, q_k in ((2.3715, "C_2.3715", "Q_2.3715"), (2.0, "C_2.0", "Q_2.0")):
                        cv = round(a * r + om * l_mb + (l_nb - l_mb), 2)
                        qv = round(0.5 * a * r + om * l_mb + (l_nb - l_mb), 2)
                        if cv < best_p7[c_k]:
                            best_p7[c_k] = cv
                        if qv < best_p7[q_k]:
                            best_p7[q_k] = qv
                            if om == 2.3715:
                                best_cfg = ("Prop7_SM", n_p, a, b)
                    break
    return {
        "instance": (m, n_tot, k_dim, r),
        "bbc20_overoptimistic": {k: round(bbc[k], 2) for k in ("C_Dense_w2.3715_bit", "Q_Dense_w2.3715_bit", "C_Dense_w2.0_bit", "Q_Dense_w2.0_bit")},
        "prop7_and_maxminors": best_p7,
        "best_cfg_w23715": best_cfg,
    }


def main() -> None:
    print("=" * 88)
    print("Phase 8 Breakthrough #4: Aliquot-v8-Dual-Sub30KB End-to-End Verification & Analysis")
    print("=" * 88)

    dfr_chk = verify_exhaustive_lwr35_dfr0()
    print(f"[1] 35-ary LWR DFR=0 exhaustive check: {dfr_chk['cases_verified']:,} cases, DFR={dfr_chk['dfr']}")

    mrd = BinaryGabidulinMRDE2(0x11D)
    mrd_11d = mrd.exhaustive_rank_audit()
    mrd_11b = BinaryGabidulinMRDE2(0x11B).exhaustive_rank_audit()
    assert mrd_11d["rank_histogram"] == mrd_11b["rank_histogram"]
    print(f"[2] [7,2] MRD-E2 (16,383 matrices): rank hist={mrd_11d['rank_histogram']}, ker<=2 deterministic!")

    # Live Rank Gabidulin tests at ranks 0, 1, 54, 55
    rk_kem = AliquotRankv8MRD2KEM(RANK_V8_MRD2_113)
    rng = np.random.default_rng(20261213)
    for err_rk in (0, 1, 54, 55):
        msg = rng.integers(0, 256, size=16, dtype=np.uint8).tobytes()
        val = int.from_bytes(msg, "little")
        cw = rk_kem.gab.encode([val & rk_kem.field.mask, (val >> 113) & rk_kem.field.mask])
        if err_rk > 0:
            # Build exact rank-err_rk error vector over {1, X, ..., X^{err_rk-1}}
            err_sup = [1 << j for j in range(err_rk)]
            err_vec = [0] * 112
            for idx in range(err_rk):
                err_vec[(idx * 2) % 112] ^= err_sup[idx]
            rx = [a ^ b for a, b in zip(cw, err_vec, strict=True)]
        else:
            rx = cw[:]
        m_hat, ok = rk_kem._decode_gab_to_m16_checked(rk_kem.gab.decode(rx))
        assert ok and m_hat == msg
    print("[3] Rank-v8-MRD2 (m=113, RED=0x2d) packed Gab[112,2] decode verified at ranks {0, 1, 54, 55}")

    # Verify Paired Scalar Support + MRD-E2 properties + Dual End-to-End KEM for 944 and 912
    dual_results: dict[str, Any] = {}
    for lwr_p in (LWR_V8_P35_944, LWR_V8_P35_912):
        dual = AliquotV8DualSub30KBKEM(lwr_p)
        pk, sk = dual.keygen(b"p8-dual-seed-" + str(lwr_p.n).encode())
        # Verify paired supports dim(F_A F_B) <= 48 and E2 rank >= 6 on random session
        basis_a, _, _ = dual.rank._sample_alice_secrets(sk["seed_alice"])
        for t_i in range(5):
            eta = hashlib.sha256(f"{lwr_p.n}-{t_i}".encode()).digest()
            ct, ss = dual.encaps(pk, eta)
            assert dual.decaps(sk, ct) == ss
            # Tamper checks: flip bits in LWR-u, LWR-v, Rank-u, Rank-v
            for pos in (0, lwr_p.u_bytes, lwr_p.ct_bytes, lwr_p.ct_bytes + 4000, len(ct) - 1):
                bad = bytearray(ct)
                bad[pos] ^= 0x01
                k_tamper = dual.decaps(sk, bytes(bad))
                expected_rej = _shake256(b"AliquotV8Dual-Rej|" + dual.suite_tag + sk["z_rej"] + sk["h_pk"] + bytes(bad), 32)
                assert k_tamper != ss and k_tamper == expected_rej
        # Verify live product-space rank & live C_w rank >= 6
        basis_b, _, _, _, e2_planes = dual.rank._sample_bob_secrets(b"\x11" * 32)
        prod_elems = [dual.rank.field.mul(a, b) for a in basis_a for b in basis_b]
        prod_dim = dual.rank._f2_basis_rank(prod_elems)
        assert prod_dim <= 48
        min_cw_rk = 8
        for mask_w in range(1, 1 << 14):
            # Build 7x8 matrix C_w over F_2 from e2_planes (7, 14, 8)
            rows_w = []
            for p_idx in range(7):
                row_val = 0
                for c_idx in range(8):
                    bit = 0
                    for b_i in range(14):
                        if ((mask_w >> b_i) & 1) and e2_planes[p_idx, b_i, c_idx]:
                            bit ^= 1
                    row_val |= bit << c_idx
                rows_w.append(row_val)
            min_cw_rk = min(min_cw_rk, _gf2_mat_rank_rows(rows_w))
        assert min_cw_rk >= 6
        # LWR uSVP estimate
        sec_rms = math.sqrt((lwr_p.h1 + 4 * lwr_p.h2 + 9 * lwr_p.h3) / lwr_p.n)
        beta_u, m_opt = ie._solve_primal_usvp(lwr_p.n, lwr_p.n, lwr_p.log_q, 0.5, sec_rms)
        c_svp = round(0.292 * beta_u, 2)
        q_svp = round(0.265 * beta_u, 2)
        dual_results[f"LWR-{lwr_p.n}"] = {
            "lwr_pk_bytes": lwr_p.pk_bytes,
            "lwr_ct_bytes": lwr_p.ct_bytes,
            "lwr_total_bytes": lwr_p.pk_bytes + lwr_p.ct_bytes,
            "lwr_usvp_beta": beta_u,
            "lwr_usvp_m": m_opt,
            "lwr_core_svp_c": c_svp,
            "lwr_core_svp_q": q_svp,
            "rank_pk_bytes": RANK_V8_MRD2_113.pk_bytes,
            "rank_ct_bytes": RANK_V8_MRD2_113.ct_bytes,
            "rank_total_bytes": RANK_V8_MRD2_113.pk_bytes + RANK_V8_MRD2_113.ct_bytes,
            "dual_pk_bytes": dual.pk_bytes,
            "dual_ct_bytes": dual.ct_bytes,
            "dual_total_bytes": dual.pk_bytes + dual.ct_bytes,
            "live_dim_FA_FB": prod_dim,
            "live_min_rk_Cw": min_cw_rk,
            "e1_only_spreadness_bits": 8 * 14 * 32,
            "encaps_decaps_rounds": 5,
            "rej_oracle": "AliquotV8Dual-Rej| H_rej(z, h, c) -> eps_ct = 0 (+0 B)",
        }
        print(
            f"[4] {lwr_p.name}: Dual PK={dual.pk_bytes}B CT={dual.ct_bytes}B Total={dual.pk_bytes+dual.ct_bytes}B | "
            f"uSVP beta={beta_u} ({c_svp}C/{q_svp}Q) | dim(FA*FB)={prod_dim}<=48 | min rk(C_w)={min_cw_rk}>=6 | 5/5 PASS"
        )

    assert dual_results["LWR-944"]["dual_total_bytes"] == 28365
    assert dual_results["LWR-912"]["dual_total_bytes"] == 27805

    v7_floor = compute_rank_v7_am_gm_floor()
    q128_bar = verify_q128_conditional_barrier()
    print(f"[5] v7 AM-GM exact floor: {v7_floor['am_gm_floor_bytes']}B at {v7_floor['am_gm_optimal_shape']} (saves {v7_floor['savings_vs_8x21']}B vs 8x21)")
    print(f"[6] Q128 conditional barrier: D <= {q128_bar['barrier_max_D']} (min wire D>=35 is {q128_bar['min_wire_D_ge_35']}B > {q128_bar['remaining_rank_budget_sub30kb']}B)")

    crypt = {
        "hyp2_direct_rank8": screen_alice_and_expanded_rank4("Hyp2-Direct-Rank8", 113, 66, 32, 8),
        "hyp2_expanded_H_xiH_rank4": screen_alice_and_expanded_rank4("Hyp2-Expand-Rank4", 113, 132, 98, 4),
        "hyp1_direct_rank8": screen_alice_and_expanded_rank4("Hyp1-Direct-Rank8", 127, 65, 32, 8),
        "hyp1_expanded_H_xiH_rank4": screen_alice_and_expanded_rank4("Hyp1-Expand-Rank4", 127, 130, 97, 4),
        "mrd_e2_security_note": (
            "Randomization M_L G_i M_R hides the canonical Gabidulin basis, eliminating all s >= 3 "
            "Mixed-RSL kernels deterministically; fresh-coin E_1 spreadness preserves >= 3,584 bits. "
            "New hardness assumption (paired scalar support + hidden MRD equivalence) requires dedicated analysis."
        ),
    }
    print(
        f"[7] Hyp2 Alice Prop7/MM: Direct (113,66,32,8) -> {crypt['hyp2_direct_rank8']['prop7_and_maxminors']}; "
        f"Expanded [H|xi H] (113,132,98,4) -> {crypt['hyp2_expanded_H_xiH_rank4']['prop7_and_maxminors']}"
    )

    out_payload = {
        "status": "PHASE8_SUB30KB_DUAL_KEM_VERIFIED",
        "lwr35_dfr0": dfr_chk,
        "mrd_e2_exhaustive": mrd_11d,
        "duals": dual_results,
        "hyp1_paired_127_dual944_bytes": 16581 + RANK_V8_PAIRED_127.pk_bytes + RANK_V8_PAIRED_127.ct_bytes,
        "v7_am_gm_floor": v7_floor,
        "q128_conditional_barrier": q128_bar,
        "cryptanalysis": crypt,
    }
    out_path = Path(__file__).resolve().parent / "sub30kb_kem_results.json"
    out_path.write_bytes((json.dumps(out_payload, indent=2) + "\n").encode("utf-8"))
    print(f"[8] Saved -> {out_path}")


if __name__ == "__main__":
    main()

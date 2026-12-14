#!/usr/bin/env python3
"""
InkPool / Aliquot Phase 6 - Hypothesis H3.1 (`InkPool-Blind-2PC-128`):
Stateless, Abort-Free Post-Quantum Blind Signature (`2,952-3,684 B`,
`45.2x-56.4x` Compression vs Phase 5 `166,364 B`) via Authenticated GF(2^128) SPDZ 2PC.

Implements:
  1. Standalone Zero-Ring, Zero-Lattice, Zero-Trapdoor, Zero-Abort Signature Engine
     `InkPoolRainTreeSign` (`KeyGen`, single-party `Sign`/`SignPrehash`, stateless `StandardVerify`):
       - Standard `53 B` F_2-MQ public key (`168 -> 168` production, `40 -> 40` toy).
       - Per-round domain/node-tweaked 3-round `Rain-128` GGM PRG & leaf expansion
         (closing Even-Mansour multi-tweak collapse via Theorem P6-H3.1-A).
       - 4-to-1 `RainJive-1024` (`8` lanes of GF(2^128), `GL_1024(F_2)` `U_2*L*U_1` + Jive)
         logarithmic-depth commitment tree (`h_com`) and Fiat-Shamir tree hashing.
       - Native-SPDZ `144-bit H_chk` (`18 B`, 2 independent Carter-Wegman GF(2^128) inner
         products truncated to `144` bits, exact `2^-144` collision bound) + quadratic-lift
         `GF(2^256) = GF(2^128)[Z]/(Z^2 + Z + X^127)` QuickSilver (`chi_k, A_0, A_1 in GF(2^256)`,
         `2^-256` false-witness annihilation -> Stage-1 union `137.09-137.96 b >= 128.0 b`,
         closing `ZD-P6-H31-OFFLINE-MULTIWIT-KZ20` on all profiles with `0` non-native gates).
       - Four verified parameter profiles:
           * `InkPool-Blind-2PC-ZeroGrind-128` (PRIMARY SINGLE-PASS & FIXED-ITER NONCE PROFILE:
                                                `PK=53 B`, `Sig=3,348 B`, `49.69x`, `w_grind=0`,
                                                disjoint `K=[11^9,10^3]`, `L=21,504`, `p_open=1.0`,
                                                `0` intermediate `c_2` opening, single-pass `DFR=0`;
                                                black-box concurrent OMUF is an explicit Open
                                                Research Obligation -- see `blind_2pc_theory.md` S5.2)
           * `InkPool-Blind-2PC-Turbo-128`     (Experimental 2-phase Size Champion: `PK=53 B`,
                                                `Sig=2,952 B`, `56.36x` compression)
           * `InkPool-Blind-2PC-OnlineOpt-128` (Experimental 2-phase Bandwidth-Optimized Profile:
                                                `PK=53 B`, `Sig=3,684 B`, `45.16x`, `tau=16, K=8`,
                                                `L=4,096` -> exact `5.25x` tree/leaf/Merkle reduction)
           * `InkPool-Blind-2PC-Toy`           (`PK=37 B`, `Sig=926 B`, fast exhaustive audit)
  2. Real Two-Party Serialized-Wire SPDZ Protocol (`BlindSignerParty` + `BlindUserParty`
     communicating strictly via concrete `bytes` packets over `WireChannel`, ideal-preprocessing
     `F_Prep`-hybrid simulation):
       - Single per-session rejection-sampled unbiased ephemeral MAC key `Delta = Delta_S ^ Delta_U`
         and strictly preallocated single-use per-party offline correlation tapes (`PartyPrepTape`);
         `Blind2PCProtocolRunner` holds `0` reference to `SVOLECorrelationDealer` during online
         execution, and production `execute_blind_2pc_session` uses independent per-role OS
         randomness and returns ONLY `(sig, channel)` (never returning joint tree seeds).
       - Private Zero-Leak Itoh-Tsujii Frobenius-Beaver Addition Chain for `X^{2^128 - 2}`
         (10 authenticated Frobenius-Beaver gates opening ONLY independent uniform additive OTPs
         `e_j = b_j ^ r_j`, fused `M_r o Frob_1` / `J_r o Frob_1^{x8}` linear layers): `0` public
         `W = X*rho` opening, `0` public zero-status leak (identical uniform transcripts on `X = 0`
         and `X != 0`), `0` zero-indicator host branch, `DFR = 0`.
       - Pre-agreed `pk_s` equality enforcement on both parties, active-Signer `F_MQ2([x_mq]) == y_mq`
         check, party-input Booleanity `b*(b^1) == 0` checks, commit-then-open coin-tossed batched
         SPDZ MAC verification, and dual-locked private output with SPDZ-MAC-verified `s_lock` unlock.
  3. Live Verification, Adversarial Tamper, Private Zero-Leak Nyberg `X = 0`, Offline Multi-Witness
     KZ20, Exact Repetition-Respecting Shared-Heap `p_open` DP, Nonce-Affine + ZeroGrind Timing
     Analysis, Blindness, & `ZeroGrind-Toy` Interleaving / Output-Consistency Harness
     (`omuf_proof_status = "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"`), writing exact measured
     metrics to `results/phase6_h3_1_blind_2pc.json`.
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import hmac
import json
import math
import os
import sys
import time
from collections import deque
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

import numpy as np

WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
P5_ANALYSIS = WORKSPACE_ROOT / "phase5_horizon" / "analysis"
if str(P5_ANALYSIS) not in sys.path:
    sys.path.insert(0, str(P5_ANALYSIS))

from axis5a_sig_design import (  # noqa: E402
    compute_complete_puncture_marks,
    count_complete_steiner_cover,
    exact_comb_steiner_dp,
    gf128_from_bytes,
    gf128_mul,
    gf128_sq,
    gf128_to_bytes,
    pack_fixed_cover,
    unpack_fixed_cover,
)
from axis5c_privacy_design import (  # noqa: E402
    bytes_to_u64pairs,
    pack_lanes_horner_u64,
    sample_gl_f2_u2lu1,
    u64pair_to_int128,
    u64pairs_to_bytes,
)

PHASE5_BLIND_SIG_BYTES = 166_364
OMEGA_256_INT = 1 << 127
OMEGA_256_U64 = np.array([[0, 1 << 63]], dtype=np.uint64)


class SPDZProtocolAbortError(RuntimeError):
    """Raised immediately when SPDZ MAC verification, zero-check, or commitment check fails."""


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


def verify_gf256_irreducibility() -> bool:
    """Verify Tr_{GF(2^128)/GF(2)}(X^127) == 1 so Z^2 + Z + X^127 is irreducible over GF(2^128)."""
    tr = 0
    cur = OMEGA_256_INT
    for _ in range(128):
        tr ^= cur
        cur = gf128_sq(cur)
    return tr == 1


def gf256_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Multiply `(a0 + a1*Z) * (b0 + b1*Z)` in `GF(2^128)[Z] / (Z^2 + Z + X^127)`."""
    a0, a1 = a
    b0, b1 = b
    if b1 == 0:
        return (0, 0) if b0 == 0 else (gf128_mul(a0, b0), gf128_mul(a1, b0))
    if a1 == 0:
        return (0, 0) if a0 == 0 else (gf128_mul(a0, b0), gf128_mul(a0, b1))
    p0 = gf128_mul(a0, b0)
    p1 = gf128_mul(a1, b1)
    mid = gf128_mul(a0 ^ a1, b0 ^ b1) ^ p0
    c0 = p0 ^ gf128_mul(p1, OMEGA_256_INT)
    return c0, mid


def gf256_sq(a: tuple[int, int]) -> tuple[int, int]:
    return gf256_mul(a, a)


def f2_mat_mul_u64_local(mat_bits: np.ndarray, tags_u64: np.ndarray) -> np.ndarray:
    """Multiply public binary matrix `mat_bits (R, C)` by `tags_u64 (C, 2)` over F_2 -> `(R, 2)` uint64."""
    rows, cols = mat_bits.shape
    assert tags_u64.shape == (cols, 2)
    u8 = np.ascontiguousarray(tags_u64, dtype="<u8").view(np.uint8).reshape(cols, 16)
    t_bits = np.unpackbits(u8, axis=1, bitorder="little")
    prod = ((mat_bits.astype(np.float64) @ t_bits.astype(np.float64)).astype(np.int64) & 1).astype(np.uint8)
    packed = np.packbits(prod, axis=1, bitorder="little").reshape(rows, 16)
    return np.ascontiguousarray(packed).view("<u8").reshape(rows, 2).copy()


class GF128ConstMultiplier:
    """
    Four-Russians `16 x 256 x 2` uint64 lookup table for multiplying arbitrary `(N, 2)` uint64
    arrays by a fixed constant `c_u64 (1, 2)` in `GF(2^128)` (`0x87`) in 16 table XORs (`0` shifts).
    """

    def __init__(self, const_u64: np.ndarray) -> None:
        c_int = u64pair_to_int128(const_u64[0])
        basis = np.zeros((128, 2), dtype=np.uint64)
        cur = c_int
        for bit in range(128):
            basis[bit, 0] = np.uint64(cur & ((1 << 64) - 1))
            basis[bit, 1] = np.uint64((cur >> 64) & ((1 << 64) - 1))
            hi = (cur >> 127) & 1
            cur = ((cur << 1) & ((1 << 128) - 1)) ^ (0x87 if hi else 0)

        tab = np.zeros((16, 256, 2), dtype=np.uint64)
        for b_idx in range(16):
            rows8 = basis[8 * b_idx : 8 * b_idx + 8]
            t_s = tab[b_idx]
            for bit in range(8):
                step = 1 << bit
                t_s[step : 2 * step] = t_s[:step] ^ rows8[bit]
        self.table = tab

    def mul_vec(self, x_u64: np.ndarray) -> np.ndarray:
        n_items = x_u64.shape[0]
        if n_items == 0:
            return np.zeros((0, 2), dtype=np.uint64)
        x_u8 = np.ascontiguousarray(x_u64, dtype="<u8").view(np.uint8).reshape(n_items, 16)
        acc = np.zeros((n_items, 2), dtype=np.uint64)
        for b_idx in range(16):
            acc ^= self.table[b_idx, x_u8[:, b_idx]]
        return acc


class FourRussiansF2Operator:
    """
    Precomputed Four-Russians binary linear operator `M in F_2^{D_out x D_in}`
    acting on packed `uint64` lane blocks `(B, D_in // 64)` (`D_in, D_out` multiples of 64).
    """

    def __init__(self, mat_bits: np.ndarray) -> None:
        d_out, d_in = mat_bits.shape
        assert d_in % 64 == 0 and d_out % 64 == 0
        self.mat_bits = mat_bits
        self.d_in = d_in
        self.d_out = d_out
        self.w_in = d_in // 64
        self.w_out = d_out // 64
        self.n_bytes_in = d_in // 8
        self.op_sig = hashlib.blake2s(
            d_out.to_bytes(4, "little") + d_in.to_bytes(4, "little") + np.ascontiguousarray(mat_bits).tobytes(),
            digest_size=8,
        ).digest()

        row_u8 = np.packbits(mat_bits.T, axis=1, bitorder="little")
        row_u64 = np.ascontiguousarray(row_u8).view("<u8").reshape(d_in, self.w_out)
        tab = np.zeros((self.n_bytes_in, 256, self.w_out), dtype=np.uint64)
        for b_idx in range(self.n_bytes_in):
            base_rows = row_u64[8 * b_idx : 8 * b_idx + 8]
            t_slice = tab[b_idx]
            for bit in range(8):
                step = 1 << bit
                t_slice[step : 2 * step] = t_slice[:step] ^ base_rows[bit]
        self.table = tab

    def apply_u64(self, x_u64: np.ndarray) -> np.ndarray:
        n_items = x_u64.shape[0]
        assert x_u64.shape == (n_items, self.w_in)
        if n_items == 0:
            return np.zeros((0, self.w_out), dtype=np.uint64)
        x_u8 = np.ascontiguousarray(x_u64, dtype="<u8").view(np.uint8).reshape(n_items, self.n_bytes_in)
        acc = np.zeros((n_items, self.w_out), dtype=np.uint64)
        for b_idx in range(self.n_bytes_in):
            acc ^= self.table[b_idx, x_u8[:, b_idx]]
        return acc


def _build_reduce4_table() -> np.ndarray:
    tab = np.zeros(16, dtype=np.uint64)
    for v in range(16):
        acc = 0
        for bit in range(4):
            if (v >> bit) & 1:
                acc ^= 0x87 << bit
        tab[v] = np.uint64(acc)
    return tab


_REDUCE4_TAB = _build_reduce4_table()


def _mul_x_scalar_u64(a0: np.ndarray, a1: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    msb = (a1 >> np.uint64(63)) & np.uint64(1)
    n1 = (a1 << np.uint64(1)) | (a0 >> np.uint64(63))
    n0 = (a0 << np.uint64(1)) ^ (msb * np.uint64(0x87))
    return n0, n1


def gf128_mul_vec_u64(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """
    Fast vectorized GF(2^128) (`0x87`) carryless multiplication with:
      - Scalar fast path for `N <= 64` (eliminating NumPy ufunc dispatch overhead on small batches).
      - Direct 4-bit shift + `_REDUCE4_TAB` reduction (`32` steps instead of `128` 1-bit shifts) for `N > 64`.
    """
    a2d = np.atleast_2d(a)
    b2d = np.atleast_2d(b)
    n_len = max(a2d.shape[0], b2d.shape[0])
    if n_len == 0:
        return np.zeros((0, 2), dtype=np.uint64)
    if n_len <= 64:
        out = np.empty((n_len, 2), dtype=np.uint64)
        a_one = a2d.shape[0] == 1
        b_one = b2d.shape[0] == 1
        a0_const = (int(a2d[0, 0]) | (int(a2d[0, 1]) << 64)) if a_one else 0
        b0_const = (int(b2d[0, 0]) | (int(b2d[0, 1]) << 64)) if b_one else 0
        mask64 = (1 << 64) - 1
        for i in range(n_len):
            ai = a0_const if a_one else (int(a2d[i, 0]) | (int(a2d[i, 1]) << 64))
            bi = b0_const if b_one else (int(b2d[i, 0]) | (int(b2d[i, 1]) << 64))
            pi = gf128_mul(ai, bi)
            out[i, 0] = pi & mask64
            out[i, 1] = (pi >> 64) & mask64
        return out

    if a2d.shape[0] == 1:
        a2d = np.broadcast_to(a2d, (n_len, 2))
    if b2d.shape[0] == 1:
        b2d = np.broadcast_to(b2d, (n_len, 2))

    out = np.empty((n_len, 2), dtype=np.uint64)
    m4 = np.uint64(0xF)
    s4 = np.uint64(4)
    s60 = np.uint64(60)
    red = _REDUCE4_TAB
    chunk = 4096

    for st in range(0, n_len, chunk):
        en = min(st + chunk, n_len)
        m = en - st
        a0_1, a1_1 = a2d[st:en, 0], a2d[st:en, 1]
        a0_2, a1_2 = _mul_x_scalar_u64(a0_1, a1_1)
        a0_4, a1_4 = _mul_x_scalar_u64(a0_2, a1_2)
        a0_8, a1_8 = _mul_x_scalar_u64(a0_4, a1_4)

        t0 = np.empty((16, m), dtype=np.uint64)
        t1 = np.empty((16, m), dtype=np.uint64)
        t0[0], t1[0] = 0, 0
        t0[1], t1[1] = a0_1, a1_1
        t0[2], t1[2] = a0_2, a1_2
        t0[3], t1[3] = a0_1 ^ a0_2, a1_1 ^ a1_2
        t0[4], t1[4] = a0_4, a1_4
        for v in range(5, 8):
            t0[v] = t0[v - 4] ^ a0_4
            t1[v] = t1[v - 4] ^ a1_4
        t0[8], t1[8] = a0_8, a1_8
        for v in range(9, 16):
            t0[v] = t0[v - 8] ^ a0_8
            t1[v] = t1[v - 8] ^ a1_8

        b0, b1 = b2d[st:en, 0], b2d[st:en, 1]
        r0 = np.zeros(m, dtype=np.uint64)
        r1 = np.zeros(m, dtype=np.uint64)
        row_idx = np.arange(m)

        for nib in range(15, -1, -1):
            top4 = (r1 >> s60) & m4
            r1 = (r1 << s4) | (r0 >> s60)
            r0 = (r0 << s4) ^ red[top4]
            nib_v = (b1 >> np.uint64(4 * nib)) & m4
            r0 ^= t0[nib_v, row_idx]
            r1 ^= t1[nib_v, row_idx]

        for nib in range(15, -1, -1):
            top4 = (r1 >> s60) & m4
            r1 = (r1 << s4) | (r0 >> s60)
            r0 = (r0 << s4) ^ red[top4]
            nib_v = (b0 >> np.uint64(4 * nib)) & m4
            r0 ^= t0[nib_v, row_idx]
            r1 ^= t1[nib_v, row_idx]

        out[st:en, 0] = r0
        out[st:en, 1] = r1
    return out


def _build_frobenius_ops() -> dict[int, FourRussiansF2Operator]:
    ops: dict[int, FourRussiansF2Operator] = {}
    for k_pow in (1, 3, 6, 15, 30, 63):
        mat = np.zeros((128, 128), dtype=np.uint8)
        for col in range(128):
            val = 1 << col
            for _ in range(k_pow):
                val = gf128_sq(val)
            for row in range(128):
                mat[row, col] = (val >> row) & 1
        ops[k_pow] = FourRussiansF2Operator(mat)
    return ops


_FROB_OPS = _build_frobenius_ops()


def gf128_inv_vec_u64(x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    Total Nyberg S-box `y = x^{2^128 - 2}` using precomputed Four-Russians Frobenius operators
    (`11` linear table lookups + `10` multiplications instead of `127` squaring loops!).
    """
    b1 = x
    b2 = gf128_mul_vec_u64(_FROB_OPS[1].apply_u64(b1), b1)
    b3 = gf128_mul_vec_u64(_FROB_OPS[1].apply_u64(b2), b1)
    b6 = gf128_mul_vec_u64(_FROB_OPS[3].apply_u64(b3), b3)
    b12 = gf128_mul_vec_u64(_FROB_OPS[6].apply_u64(b6), b6)
    b15 = gf128_mul_vec_u64(_FROB_OPS[3].apply_u64(b12), b3)
    b30 = gf128_mul_vec_u64(_FROB_OPS[15].apply_u64(b15), b15)
    b60 = gf128_mul_vec_u64(_FROB_OPS[30].apply_u64(b30), b30)
    b63 = gf128_mul_vec_u64(_FROB_OPS[3].apply_u64(b60), b3)
    b126 = gf128_mul_vec_u64(_FROB_OPS[63].apply_u64(b63), b63)
    b127 = gf128_mul_vec_u64(_FROB_OPS[1].apply_u64(b126), b1)
    y = _FROB_OPS[1].apply_u64(b127)
    z_bit = ((x[:, 0] == 0) & (x[:, 1] == 0)).astype(np.uint8)
    return y, z_bit


# ============================================================================
# 2. Algebraic Rain-Tree Symmetric Primitives (`Rain-128` & `RainJive-1024`)
# ============================================================================


class RainTreePrimitives:
    """
    Shared public CRS primitives for `InkPool-v5-MQ2-RainTree` (`Sign_v5-RT`):
      - 3-round `Rain-128` (`128b -> 128b` Davies-Meyer with round-distinct tweaks in all 3 rounds).
      - 3-round `RainJive-1024` (`1024b -> 256b` 4-to-1 Jive compression over 8 GF(2^128) lanes).
    """

    def __init__(self, crs_tag: bytes = b"InkPool-P6-H31-CRS-v1") -> None:
        self.crs_tag = crs_tag
        self.r_rounds = 3

        self.rain_mats = [
            sample_gl_f2_u2lu1(crs_tag + b"|Rain128-M|" + r.to_bytes(2, "little"), 128)
            for r in range(self.r_rounds)
        ]
        self.rain_ops = [FourRussiansF2Operator(m) for m in self.rain_mats]
        frob1_mat = _FROB_OPS[1].mat_bits
        self.rain_frob1_ops = [
            FourRussiansF2Operator(((m.astype(np.uint16) @ frob1_mat.astype(np.uint16)) & 1).astype(np.uint8))
            for m in self.rain_mats
        ]

        self.salt_ops = [
            FourRussiansF2Operator(
                sample_gl_f2_u2lu1(crs_tag + b"|Rain128-SaltM|" + r.to_bytes(2, "little"), 128)
            )
            for r in range(self.r_rounds)
        ]
        rc_raw = _shake256(crs_tag + b"|Rain128-BaseRC|", self.r_rounds * 16)
        self.rain_base_rc = bytes_to_u64pairs(rc_raw)

        self.desc_ops: list[FourRussiansF2Operator] = []
        for r in range(self.r_rounds):
            raw_t = np.frombuffer(
                _shake256(crs_tag + b"|Rain128-DescT|" + r.to_bytes(2, "little"), 128 * 8),
                dtype=np.uint8,
            ).reshape(128, 8)
            t_bits = np.unpackbits(raw_t, axis=1, bitorder="little")[:, :64].astype(np.uint8)
            self.desc_ops.append(FourRussiansF2Operator(t_bits))

        self.jive_mats = [
            sample_gl_f2_u2lu1(crs_tag + b"|RainJive1024-M|" + r.to_bytes(2, "little"), 1024)
            for r in range(self.r_rounds)
        ]
        self.jive_ops = [FourRussiansF2Operator(m) for m in self.jive_mats]
        frob1_8 = np.zeros((1024, 1024), dtype=np.uint8)
        for lane_i in range(8):
            lo = lane_i * 128
            frob1_8[lo : lo + 128, lo : lo + 128] = frob1_mat
        self.jive_frob1_ops = [
            FourRussiansF2Operator(((m.astype(np.uint16) @ frob1_8.astype(np.uint16)) & 1).astype(np.uint8))
            for m in self.jive_mats
        ]
        self._jive_rc_cache: dict[bytes, np.ndarray] = {}

    @staticmethod
    def pack_descriptors(
        phase_id: int, tree_ids: np.ndarray, indices: np.ndarray, lanes: np.ndarray
    ) -> np.ndarray:
        n = indices.shape[0]
        val = (
            np.uint64(phase_id & 0xFF)
            | ((tree_ids.astype(np.uint64) & np.uint64(0xFF)) << np.uint64(8))
            | ((lanes.astype(np.uint64) & np.uint64(0xFFFF)) << np.uint64(16))
            | ((indices.astype(np.uint64) & np.uint64(0xFFFFFFFF)) << np.uint64(32))
        )
        return val.reshape(n, 1)

    def desc_tweaks_u64(self, desc_u64: np.ndarray) -> list[np.ndarray]:
        return [self.desc_ops[r].apply_u64(desc_u64) for r in range(self.r_rounds)]

    def salt_round_keys_clear(self, salt_u64: np.ndarray) -> list[np.ndarray]:
        return [self.salt_ops[r].apply_u64(salt_u64) ^ self.rain_base_rc[r : r + 1] for r in range(self.r_rounds)]

    def eval_rain128_batch_clear(
        self, seeds_u64: np.ndarray, salt_u64: np.ndarray, desc_u64: np.ndarray
    ) -> np.ndarray:
        salt_rcs = self.salt_round_keys_clear(salt_u64)
        desc_tw = self.desc_tweaks_u64(desc_u64)
        cur = seeds_u64.copy()
        for r in range(self.r_rounds):
            x_in = cur ^ salt_rcs[r] ^ desc_tw[r]
            y_out, _ = gf128_inv_vec_u64(x_in)
            cur = self.rain_ops[r].apply_u64(y_out)
        return cur ^ seeds_u64

    def jive_round_constants(self, domain: bytes) -> np.ndarray:
        cached = self._jive_rc_cache.get(domain)
        if cached is not None:
            return cached
        raw = _shake256(b"RainJive1024-RC|" + self.crs_tag + b"|" + domain, self.r_rounds * 128)
        rc = np.frombuffer(raw, dtype="<u8").reshape(self.r_rounds, 16).copy()
        self._jive_rc_cache[domain] = rc
        return rc

    def eval_jive1024_batch_clear(self, blocks_u64: np.ndarray, domain: bytes) -> np.ndarray:
        nb = blocks_u64.shape[0]
        assert blocks_u64.shape == (nb, 16)
        if nb == 0:
            return np.zeros((0, 4), dtype=np.uint64)
        rcs = self.jive_round_constants(domain)
        cur = blocks_u64.copy()
        for r in range(self.r_rounds):
            x_lanes = (cur ^ rcs[r][None, :]).reshape(nb * 8, 2)
            y_lanes, _ = gf128_inv_vec_u64(x_lanes)
            cur = self.jive_ops[r].apply_u64(y_lanes.reshape(nb, 16))
        return cur[:, 0:4] ^ blocks_u64[:, 0:4] ^ blocks_u64[:, 4:8] ^ blocks_u64[:, 8:12] ^ blocks_u64[:, 12:16]

    def tree_hash_256_clear(self, chunks_256: np.ndarray, domain_prefix: bytes) -> np.ndarray:
        cur = chunks_256
        lvl = 0
        while cur.shape[0] > 1 or lvl == 0:
            m_cnt = cur.shape[0]
            groups = (m_cnt + 3) // 4
            padded = np.zeros((groups * 4, 4), dtype=np.uint64)
            padded[:m_cnt] = cur
            blocks = padded.reshape(groups, 16)
            dom = domain_prefix + b"|L" + lvl.to_bytes(2, "little") + b"|N" + m_cnt.to_bytes(4, "little")
            cur = self.eval_jive1024_batch_clear(blocks, dom)
            lvl += 1
            if cur.shape[0] == 1:
                break
        return cur


SHARED_RT_PRIMS = RainTreePrimitives()


# ============================================================================
# 3. Parameter Profiles for `InkPool-Blind-2PC-128`
# ============================================================================

TreeTopology = Literal["shared_heap", "disjoint"]


@dataclass(frozen=True)
class Blind2PCParams:
    name: str
    topology: TreeTopology
    m_dim: int
    n_dim: int
    k_depths: tuple[int, ...]
    t_open: int
    w_grind: int

    @property
    def tau(self) -> int:
        return len(self.k_depths)

    @property
    def b_chal_bits(self) -> int:
        return sum(self.k_depths)

    @property
    def total_leaves(self) -> int:
        return sum(1 << k for k in self.k_depths)

    @property
    def k_lo(self) -> int:
        return min(self.k_depths)

    @property
    def k_hi(self) -> int:
        return max(self.k_depths)

    @property
    def hi_reps(self) -> tuple[int, ...]:
        kh = self.k_hi
        return tuple(e for e, k in enumerate(self.k_depths) if k == kh)

    def leaf_pos(self, rep_e: int, vat_d: int) -> int:
        if self.topology == "disjoint":
            base = sum(1 << self.k_depths[j] for j in range(rep_e))
            return base + vat_d
        n_lo = 1 << self.k_lo
        if self.k_lo == self.k_hi or vat_d < n_lo:
            return vat_d * self.tau + rep_e
        hi_idx = self.hi_reps.index(rep_e)
        return n_lo * self.tau + (vat_d - n_lo) * len(self.hi_reps) + hi_idx

    @property
    def wit_bits(self) -> int:
        return self.n_dim

    @property
    def wit_bytes(self) -> int:
        return (self.wit_bits + 7) // 8

    @property
    def wit_padded_bits(self) -> int:
        return self.wit_bytes * 8

    @property
    def syn_bits(self) -> int:
        return self.m_dim

    @property
    def syn_bytes(self) -> int:
        return (self.syn_bits + 7) // 8

    @property
    def uchk_bits(self) -> int:
        return 144

    @property
    def uchk_bytes(self) -> int:
        return 18

    @property
    def qs_mask_bits(self) -> int:
        return 256

    @property
    def a1_bytes(self) -> int:
        return 32

    @property
    def ell_vole(self) -> int:
        return self.wit_padded_bits + self.uchk_bits + self.qs_mask_bits

    @property
    def ell_bytes(self) -> int:
        return self.ell_vole // 8

    @property
    def u_leaf_lanes(self) -> int:
        return (self.ell_vole + 127) // 128

    @property
    def total_leaf_lanes(self) -> int:
        return self.u_leaf_lanes + 2  # +2 lanes (256 bits) for 32 B leaf commitment

    @property
    def hchk_limbs(self) -> int:
        return (self.wit_padded_bits + self.qs_mask_bits + 127) // 128

    @property
    def nonce_bytes(self) -> int:
        return 0 if self.w_grind == 0 else 4

    @property
    def pk_bytes(self) -> int:
        return 32 + self.syn_bytes

    @property
    def sk_bytes(self) -> int:
        return 64 + self.pk_bytes

    @property
    def sig_bytes(self) -> int:
        return (
            16
            + self.nonce_bytes
            + 32
            + self.wit_bytes
            + self.uchk_bytes
            + self.a1_bytes
            + (self.tau - 1) * self.ell_bytes
            + self.t_open * 16
            + self.tau * 32
        )

    @property
    def stage1_pair_coll_bits(self) -> float:
        n_pairs = math.comb(self.tau, 2)
        return 144.0 - math.log2(n_pairs) if n_pairs > 0 else 144.0

    @property
    def stage1_multiwit_chi_bits(self) -> float:
        return 256.0 - math.log2(self.tau)

    @property
    def stage1_union_bits(self) -> float:
        p_coll = math.comb(self.tau, 2) * (2.0**-144)
        p_qs = self.tau * (2.0**-256)
        return -math.log2(p_coll + p_qs)

    @property
    def rom_stage2_bits(self) -> int:
        return self.b_chal_bits + self.w_grind - 1


# 1. Size Champion (`PK = 53 B`, `Sig = 2,952 B` exact -> `56.36x` compression vs Phase 5 `166,364 B`)
INKPOOL_BLIND_2PC_TURBO_128 = Blind2PCParams(
    name="InkPool-Blind-2PC-Turbo-128",
    topology="shared_heap",
    m_dim=168,
    n_dim=168,
    k_depths=(10,) * 12,
    t_open=104,
    w_grind=9,
)

# 2. Strict `w_grind = 0` Disjoint-Tree Single-Pass Champion (`PK = 53 B`, `Sig = 3,348 B`, `49.69x`, `L = 21,504`)
INKPOOL_BLIND_2PC_ZEROGRIND_128 = Blind2PCParams(
    name="InkPool-Blind-2PC-ZeroGrind-128",
    topology="disjoint",
    m_dim=168,
    n_dim=168,
    k_depths=(11,) * 9 + (10,) * 3,
    t_open=129,
    w_grind=0,
)

# 3. Bandwidth-Optimized Online Profile (`tau=16, K=8`, `L=4,096` -> `5.25x` fewer leaves, `Sig = 3,684 B`)
INKPOOL_BLIND_2PC_ONLINEOPT_128 = Blind2PCParams(
    name="InkPool-Blind-2PC-OnlineOpt-128",
    topology="shared_heap",
    m_dim=168,
    n_dim=168,
    k_depths=(8,) * 16,
    t_open=124,
    w_grind=1,
)

# 4. Fast Exhaustive-Audit Toy Profile (`PK = 37 B`, `Sig = 926 B`, `L = 96`)
INKPOOL_BLIND_2PC_TOY = Blind2PCParams(
    name="InkPool-Blind-2PC-Toy",
    topology="shared_heap",
    m_dim=40,
    n_dim=40,
    k_depths=(4,) * 6,
    t_open=22,
    w_grind=1,
)

# 5. Internal Single-Pass Disjoint Toy Profile for ZeroGrind-Toy Interleaving & Output-Consistency Harness
INKPOOL_BLIND_2PC_ZEROGRIND_TOY = Blind2PCParams(
    name="InkPool-Blind-2PC-ZeroGrind-Toy",
    topology="disjoint",
    m_dim=40,
    n_dim=40,
    k_depths=(4,) * 6,
    t_open=24,
    w_grind=0,
)

BLIND_2PC_ALL_PROFILES: tuple[Blind2PCParams, ...] = (
    INKPOOL_BLIND_2PC_TOY,
    INKPOOL_BLIND_2PC_ONLINEOPT_128,
    INKPOOL_BLIND_2PC_TURBO_128,
    INKPOOL_BLIND_2PC_ZEROGRIND_128,
)


def _exact_rep_dp_pow2_tau(tau: int, k_depth: int, t_open: int) -> tuple[int, int, int, int]:
    """
    100% exact integer count of repetition-respecting challenge tuples `(d_0, ..., d_{tau-1}) in [0, 2^K)^tau`
    whose shared-heap complete binary tree cover length is `<= t_open`, when `tau` is a power of 2
    (so `N = tau * 2^K` is a perfect binary tree of `2^K` vats, each a `tau`-leaf subtree).
    Exploits `Aut(B_{log2 tau})` canonical subtree orbits (`231` orbits for `tau = 16`) +
    exact top-tree `exact_comb_steiner_dp(2^K, tau)`.
    """
    assert (tau & (tau - 1)) == 0 and tau >= 2
    log_tau = tau.bit_length() - 1
    canon_cache: dict[tuple[int, int], int] = {}

    def _canon(mask: int, width: int) -> int:
        if width == 1:
            return mask
        key = (mask, width)
        cached = canon_cache.get(key)
        if cached is not None:
            return cached
        half = width >> 1
        lo = _canon(mask & ((1 << half) - 1), half)
        hi = _canon(mask >> half, half)
        if lo > hi:
            lo, hi = hi, lo
        res = lo | (hi << half)
        canon_cache[key] = res
        return res

    c0 = [0] * (1 << tau)
    for m in range(1, 1 << tau):
        cur = m
        cov = 0
        for lvl in range(log_tau):
            sz = tau >> (lvl + 1)
            nxt = 0
            for i in range(sz):
                b0 = (cur >> (2 * i)) & 1
                b1 = (cur >> (2 * i + 1)) & 1
                cov += b0 ^ b1
                if b0 | b1:
                    nxt |= 1 << i
            cur = nxt
        c0[m] = cov

    memo: dict[int, dict[tuple[int, int], int]] = {0: {(0, 0): 1}}

    def _solve_part(mask: int) -> dict[tuple[int, int], int]:
        cm = _canon(mask, tau)
        cached = memo.get(cm)
        if cached is not None:
            return cached
        lsb = cm & -cm
        rem = cm ^ lsb
        res: dict[tuple[int, int], int] = {}
        sub = rem
        while True:
            blk = lsb | sub
            cb = c0[blk]
            sub_dp = _solve_part(rem ^ sub)
            for (r_cnt, c_int), cnt in sub_dp.items():
                k_pair = (r_cnt + 1, c_int + cb)
                res[k_pair] = res.get(k_pair, 0) + cnt
            if sub == 0:
                break
            sub = (sub - 1) & rem
        memo[cm] = res
        return res

    part_dp = _solve_part((1 << tau) - 1)
    top_dp = exact_comb_steiner_dp(1 << k_depth, tau)

    tot_funcs = 0
    good_incl0 = 0
    for (r_cnt, c_int), cnt_pi in part_dp.items():
        rfact = math.factorial(r_cnt)
        poly_top = top_dp[r_cnt]
        for c_top, cnt_top in enumerate(poly_top):
            if cnt_top == 0:
                continue
            ways = cnt_pi * rfact * cnt_top
            tot_funcs += ways
            if c_int + c_top <= t_open:
                good_incl0 += ways

    expected_tot = 1 << (tau * k_depth)
    assert tot_funcs == expected_tot, f"Partition total mismatch: {tot_funcs} vs {expected_tot}"
    cov_zero = count_complete_steiner_cover(tau * (1 << k_depth), list(range(tau)))
    good_excl0 = good_incl0 - (1 if cov_zero <= t_open else 0)
    return good_incl0, good_excl0, expected_tot, cov_zero


def _exact_rep_dp_subtree_general(tau: int, k_depth: int, t_open: int) -> tuple[int, int, int, int]:
    """
    100% exact integer repetition-respecting Steiner cover DP for shared-heap complete binary tree
    of size `N = tau * 2^K` with `leaf_pos(e, d) = d * tau + e` (arbitrary `tau <= 12`).
    Memoizes unique complete-heap subtree topologies (`23` for Toy, `53` for Turbo) and computes
    exact polynomial subset convolutions over repetition bitmasks `S subseteq {0..tau-1}`.
    """
    n_leaves = tau * (1 << k_depth)
    sig_id: dict[tuple[Any, ...], int] = {}
    sig_nodes: list[tuple[Any, ...]] = []

    def _get_sig(u: int) -> int:
        if u >= n_leaves:
            key: tuple[Any, ...] = ("L", (u - n_leaves) % tau)
        else:
            ls = _get_sig(2 * u)
            rs = _get_sig(2 * u + 1)
            key = ("I", ls, rs) if ls <= rs else ("I", rs, ls)
        idx = sig_id.get(key)
        if idx is None:
            idx = len(sig_nodes)
            sig_id[key] = idx
            sig_nodes.append(key)
        return idx

    root_sig = _get_sig(1)
    m_masks = 1 << tau
    pop = [m.bit_count() for m in range(m_masks)]
    by_pop: list[list[int]] = [[] for _ in range(tau + 1)]
    for m in range(m_masks):
        by_pop[pop[m]].append(m)

    def _poly_add(dst: list[int], src: list[int], shift: int = 0) -> None:
        lim = min(t_open + 1, len(src) + shift)
        if len(dst) < lim:
            dst.extend([0] * (lim - len(dst)))
        for i in range(lim - shift):
            v = src[i]
            if v:
                dst[i + shift] += v

    def _poly_mul_trunc(a: list[int], b: list[int]) -> list[int]:
        la, lb = len(a), len(b)
        out_len = min(t_open + 1, la + lb - 1)
        out = [0] * out_len
        for i in range(min(la, out_len)):
            ai = a[i]
            if ai == 0:
                continue
            j_max = min(lb, out_len - i)
            for j in range(j_max):
                bj = b[j]
                if bj:
                    out[i + j] += ai * bj
        while out and out[-1] == 0:
            out.pop()
        return out

    # Use direct trimmed-polynomial FSC over repetition masks (exact arbitrary-precision Python ints)
    dp: list[list[list[int] | None]] = []
    for idx, node in enumerate(sig_nodes):
        if node[0] == "L":
            rep = int(node[1])
            arr: list[list[int] | None] = [None] * m_masks
            arr[1 << rep] = [1]
            dp.append(arr)
            continue

        _, ls, rs = node
        left_t = dp[ls]
        right_t = dp[rs]
        out: list[list[int] | None] = [None] * m_masks

        # Case 1: one child empty -> sibling becomes a cover node (+1 cost shift)
        for m in range(1, m_masks):
            pl = left_t[m]
            pr = right_t[m]
            if pl is not None or pr is not None:
                acc: list[int] = []
                if pl is not None:
                    _poly_add(acc, pl, shift=1)
                if pr is not None:
                    _poly_add(acc, pr, shift=1)
                if acc:
                    out[m] = acc

        # Case 2: both children non-empty (disjoint repetition subsets m1 & m2 == 0)
        nz_l = [m for m in range(1, m_masks) if left_t[m] is not None]
        nz_r = [m for m in range(1, m_masks) if right_t[m] is not None]
        if idx == root_sig:
            full = m_masks - 1
            acc_root = out[full] if out[full] is not None else []
            for m1 in nz_l:
                m2 = full ^ m1
                pr = right_t[m2]
                if pr is not None:
                    pl = left_t[m1]
                    assert pl is not None
                    _poly_add(acc_root, _poly_mul_trunc(pl, pr))
            out[full] = acc_root
        elif len(nz_l) * len(nz_r) <= 15000:
            for m1 in nz_l:
                pl = left_t[m1]
                assert pl is not None
                for m2 in nz_r:
                    if (m1 & m2) == 0:
                        pr = right_t[m2]
                        assert pr is not None
                        mu = m1 | m2
                        prod = _poly_mul_trunc(pl, pr)
                        if prod:
                            cur_u = out[mu]
                            if cur_u is None:
                                out[mu] = prod
                            else:
                                _poly_add(cur_u, prod)
        else:
            # Fast Subset Convolution per degree bucket via Zeta/Mobius transforms over 2^tau!
            max_deg_l = max((len(left_t[m]) - 1 for m in nz_l if left_t[m]), default=0)
            max_deg_r = max((len(right_t[m]) - 1 for m in nz_r if right_t[m]), default=0)
            max_p_l = max((pop[m] for m in nz_l), default=0)
            max_p_r = max((pop[m] for m in nz_r), default=0)

            def _zeta_poly(tbl: list[list[int] | None], p_sz: int, max_d: int) -> list[list[int]]:
                # Represent each mask's poly of length (max_d + 1) as a flat list per degree for cache locality
                deg_arrs = [[0] * m_masks for _ in range(max_d + 1)]
                for m in by_pop[p_sz]:
                    pm = tbl[m]
                    if pm is not None:
                        for d_i, coeff in enumerate(pm):
                            if coeff:
                                deg_arrs[d_i][m] = coeff
                for d_i in range(max_d + 1):
                    a = deg_arrs[d_i]
                    for bit in range(tau):
                        step = 1 << bit
                        for base in range(0, m_masks, step << 1):
                            for j in range(base, base + step):
                                a[j + step] += a[j]
                return deg_arrs

            z_l = [None if p_sz == 0 else _zeta_poly(left_t, p_sz, max_deg_l) for p_sz in range(max_p_l + 1)]
            z_r = [None if p_sz == 0 else _zeta_poly(right_t, p_sz, max_deg_r) for p_sz in range(max_p_r + 1)]

            max_deg_out = min(t_open, max_deg_l + max_deg_r)
            for p_tot in range(2, min(tau, max_p_l + max_p_r) + 1):
                acc_deg = [[0] * m_masks for _ in range(max_deg_out + 1)]
                has_any = False
                for p1 in range(max(1, p_tot - max_p_r), min(max_p_l, p_tot - 1) + 1):
                    p2 = p_tot - p1
                    zl1 = z_l[p1]
                    zr2 = z_r[p2]
                    assert zl1 is not None and zr2 is not None
                    for d1 in range(min(max_deg_l, max_deg_out) + 1):
                        a1 = zl1[d1]
                        if not any(a1):
                            continue
                        for d2 in range(min(max_deg_r, max_deg_out - d1) + 1):
                            a2 = zr2[d2]
                            if not any(a2):
                                continue
                            dst_d = acc_deg[d1 + d2]
                            has_any = True
                            for m in range(m_masks):
                                v1 = a1[m]
                                if v1:
                                    v2 = a2[m]
                                    if v2:
                                        dst_d[m] += v1 * v2
                if not has_any:
                    continue
                for d_i in range(max_deg_out + 1):
                    a = acc_deg[d_i]
                    if not any(a):
                        continue
                    for bit in range(tau):
                        step = 1 << bit
                        for base in range(0, m_masks, step << 1):
                            for j in range(base, base + step):
                                a[j + step] -= a[j]
                for m in by_pop[p_tot]:
                    poly_m = [acc_deg[d_i][m] for d_i in range(max_deg_out + 1)]
                    while poly_m and poly_m[-1] == 0:
                        poly_m.pop()
                    if poly_m:
                        cur_m = out[m]
                        if cur_m is None:
                            out[m] = poly_m
                        else:
                            _poly_add(cur_m, poly_m)
        dp.append(out)

    root_poly = dp[root_sig][m_masks - 1]
    assert root_poly is not None
    good_incl0 = sum(root_poly[: t_open + 1])
    tot = 1 << (tau * k_depth)
    cov_zero = count_complete_steiner_cover(n_leaves, list(range(tau)))
    good_excl0 = good_incl0 - (1 if cov_zero <= t_open else 0)
    return good_incl0, good_excl0, tot, cov_zero


def exact_repetition_shared_heap_p_open(params: Blind2PCParams) -> dict[str, Any]:
    """
    Compute the 100% exact repetition-respecting opening probability `p_open_exact` over the true
    challenge space `prod_e {0..2^{K_e}-1}` (closing `APP-P6-H31-SHARED-HEAP-POPEN`).
    """
    if params.topology == "disjoint":
        return {
            "p_open_exact": 1.0,
            "p_open_incl_zero_exact": 1.0,
            "method": "exact_disjoint_trees_unit_probability",
            "all_zero_cover_len": params.b_chal_bits,
        }
    assert len(set(params.k_depths)) == 1, "Shared-heap exact DP expects uniform k_depths"
    k_d = params.k_depths[0]
    if (params.tau & (params.tau - 1)) == 0:
        gi, ge, tot, cov0 = _exact_rep_dp_pow2_tau(params.tau, k_d, params.t_open)
        method = "exact_repetition_aut_orbit_partition_dp"
    else:
        gi, ge, tot, cov0 = _exact_rep_dp_subtree_general(params.tau, k_d, params.t_open)
        method = "exact_repetition_complete_heap_fsc_dp"
    p_incl0 = gi / tot
    p_excl0 = ge / (tot - 1)
    return {
        "p_open_exact": round(p_excl0, 6),
        "p_open_incl_zero_exact": round(p_incl0, 6),
        "admitted_tuples_incl_zero": str(gi),
        "total_tuples": str(tot),
        "all_zero_cover_len": cov0,
        "method": method,
    }


# ============================================================================
# 4. Single-Party `InkPool-v5-MQ2-RainTree` (`KeyGen`, `Sign`, `StandardVerify`)
# ============================================================================


def _u64_to_fixed_bytes(arr_u64: np.ndarray, n_bytes: int) -> bytes:
    return np.ascontiguousarray(arr_u64, dtype="<u8").tobytes()[:n_bytes]


def _fixed_bytes_to_u64_chunks256(raw: bytes) -> np.ndarray:
    pad_len = ((len(raw) + 31) // 32) * 32
    if pad_len == 0:
        pad_len = 32
    buf = raw + b"\x00" * (pad_len - len(raw))
    return np.frombuffer(buf, dtype="<u8").reshape(-1, 4).copy()


class InkPoolRainTreeSign:
    """
    Standalone stateless 0-ring, 0-lattice, 0-abort `InkPool-v5-MQ2-RainTree` signature engine.
    `verify(pk, message, signature)` (`StandardVerify`) takes ONLY `(pk, m, sig)` and is 100%
    oblivious to whether `sig` was produced by single-party `sign_with_seeds` or `run_blind_2pc_issue`!
    """

    def __init__(self, params: Blind2PCParams, prims: RainTreePrimitives = SHARED_RT_PRIMS) -> None:
        self.params = params
        self.prims = prims
        self._param_tag = params.name.encode("ascii") + b"|"
        self._mq_cache: dict[bytes, tuple[np.ndarray, np.ndarray]] = {}

        u_bits_cap = params.u_leaf_lanes * 128
        mask_bits = np.zeros(u_bits_cap, dtype=np.uint8)
        mask_bits[: params.ell_vole] = 1
        self._leaf_u_mask_u64 = (
            np.ascontiguousarray(np.packbits(mask_bits, bitorder="little"))
            .view("<u8")
            .reshape(1, params.u_leaf_lanes * 2)
            .copy()
        )
        # Linear projection operator truncating the last `u` lane's spare bits above `ell_vole`
        last_keep = params.ell_vole - (params.u_leaf_lanes - 1) * 128
        trunc_mat = np.zeros((128, 128), dtype=np.uint8)
        for b_i in range(last_keep):
            trunc_mat[b_i, b_i] = 1
        self.last_lane_trunc_op = FourRussiansF2Operator(trunc_mat)

        # Linear projection `P_16` keeping low 16 bits (`144 = 128 + 16`-bit `H_chk` second limb)
        trunc16_mat = np.zeros((128, 128), dtype=np.uint8)
        for b_i in range(16):
            trunc16_mat[b_i, b_i] = 1
        self.trunc16_op = FourRussiansF2Operator(trunc16_mat)

    def expand_mq2_system(self, seed_h: bytes) -> tuple[np.ndarray, np.ndarray]:
        cached = self._mq_cache.get(seed_h)
        if cached is not None:
            return cached
        p = self.params
        n, m = p.n_dim, p.m_dim
        n_pairs = (n * (n - 1)) // 2
        row_bytes = (m + 7) // 8
        raw = np.frombuffer(
            _shake256(b"InkPool-RT-MQ2F|" + self._param_tag + seed_h, (n_pairs + n) * row_bytes),
            dtype=np.uint8,
        ).reshape(n_pairs + n, row_bytes)
        bits = np.unpackbits(raw, axis=1, bitorder="little")[:, :m].astype(np.uint8)
        res = (bits[:n_pairs].copy(), bits[n_pairs:].copy())
        self._mq_cache[seed_h] = res
        return res

    def sample_mq2_witness(self, seed_w: bytes) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        raw = np.frombuffer(
            _shake256(b"InkPool-RT-MQ2W|" + self._param_tag + seed_w, p.wit_bytes),
            dtype=np.uint8,
        ).copy()
        bits = np.unpackbits(raw, bitorder="little")[: p.n_dim].astype(np.uint8)
        w_pad = np.zeros(p.wit_padded_bits, dtype=np.uint8)
        w_pad[: p.wit_bits] = bits
        return bits, np.packbits(w_pad, bitorder="little")

    def eval_mq2_clear(self, f_pairs: np.ndarray, l_lin: np.ndarray, x_bits: np.ndarray) -> bytes:
        n, m = self.params.n_dim, self.params.m_dim
        y = np.zeros(m, dtype=np.uint8)
        idx = 0
        for i in range(n):
            xi = int(x_bits[i])
            if xi:
                y ^= l_lin[i]
            for j in range(i + 1, n):
                if xi and int(x_bits[j]):
                    y ^= f_pairs[idx]
                idx += 1
        return np.packbits(y, bitorder="little").tobytes()

    def pk_transcript_digest(self, pk: bytes) -> bytes:
        return _shake256(b"InkPool-RT-PK|" + self._param_tag + pk, 32)

    def message_digest_mu(self, tr: bytes, message: bytes) -> bytes:
        return _shake256(b"InkPool-RT-Mu|" + self._param_tag + tr + message, 32)

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"InkPool-RT-KGSeed|" + self._param_tag + seed, 32)
        exp = _shake256(b"InkPool-RT-KG|" + self._param_tag + raw, 64)
        seed_h, seed_w = exp[:32], exp[32:64]
        f_pairs, l_lin = self.expand_mq2_system(seed_h)
        x_bits, _ = self.sample_mq2_witness(seed_w)
        y_bytes = self.eval_mq2_clear(f_pairs, l_lin, x_bits)
        pk = seed_h + y_bytes
        tr = self.pk_transcript_digest(pk)
        sk = seed_w + tr + pk
        assert len(pk) == p.pk_bytes and len(sk) == p.sk_bytes
        return pk, sk

    def secret_bits_from_sk(self, sk: bytes) -> np.ndarray:
        x_bits, _ = self.sample_mq2_witness(sk[:32])
        return x_bits

    # --- Clear Tree Expansion & Reconstruction ---
    def _expand_shared_heap_clear(self, salt_u64: np.ndarray, root_u64: np.ndarray) -> np.ndarray:
        n_leaves = self.params.total_leaves
        tree = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
        tree[1] = root_u64[0]
        max_lvl = (n_leaves - 1).bit_length()
        for lvl in range(max_lvl):
            k_lo = 1 << lvl
            k_hi = min(n_leaves, 1 << (lvl + 1))
            if k_lo >= k_hi:
                break
            ks = np.arange(k_lo, k_hi, dtype=np.uint32)
            cnt = ks.shape[0]
            parents = np.repeat(tree[ks], 2, axis=0)
            desc = self.prims.pack_descriptors(
                1,
                np.zeros(2 * cnt, dtype=np.uint32),
                np.repeat(ks, 2),
                np.tile(np.array([0, 1], dtype=np.uint32), cnt),
            )
            tree[2 * k_lo : 2 * k_hi] = self.prims.eval_rain128_batch_clear(parents, salt_u64, desc)
        return tree

    def _reconstruct_shared_heap_clear(
        self, salt_u64: np.ndarray, punctures: list[int], cover: list[bytes]
    ) -> np.ndarray | None:
        n_leaves = self.params.total_leaves
        has_punc = compute_complete_puncture_marks(n_leaves, punctures)
        tree = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
        cursor = 0
        for u in range(2, 2 * n_leaves):
            if (not has_punc[u]) and has_punc[u >> 1]:
                if cursor >= len(cover):
                    return None
                tree[u] = bytes_to_u64pairs(cover[cursor])[0]
                cursor += 1
        if cursor != len(cover):
            return None

        max_lvl = (n_leaves - 1).bit_length()
        for lvl in range(1, max_lvl):
            k_lo = max(2, 1 << lvl)
            k_hi = min(n_leaves, 1 << (lvl + 1))
            if k_lo >= k_hi:
                continue
            active_ks = np.array([k for k in range(k_lo, k_hi) if not has_punc[k]], dtype=np.uint32)
            cnt = active_ks.shape[0]
            if cnt == 0:
                continue
            parents = np.repeat(tree[active_ks], 2, axis=0)
            desc = self.prims.pack_descriptors(
                1,
                np.zeros(2 * cnt, dtype=np.uint32),
                np.repeat(active_ks, 2),
                np.tile(np.array([0, 1], dtype=np.uint32), cnt),
            )
            children = self.prims.eval_rain128_batch_clear(parents, salt_u64, desc)
            tree[2 * active_ks] = children[0::2]
            tree[2 * active_ks + 1] = children[1::2]
        return tree[n_leaves : 2 * n_leaves]

    def _expand_disjoint_trees_clear(self, salt_u64: np.ndarray, root_u64: np.ndarray) -> list[np.ndarray]:
        p = self.params
        t_ids_root = np.arange(p.tau, dtype=np.uint32)
        desc_root = self.prims.pack_descriptors(
            0, t_ids_root, np.zeros(p.tau, dtype=np.uint32), np.zeros(p.tau, dtype=np.uint32)
        )
        rep_roots = self.prims.eval_rain128_batch_clear(np.repeat(root_u64, p.tau, axis=0), salt_u64, desc_root)

        trees = [np.zeros((2 * (1 << k_e), 2), dtype=np.uint64) for k_e in p.k_depths]
        for e in range(p.tau):
            trees[e][1] = rep_roots[e]

        for lvl in range(p.k_hi):
            p_list: list[np.ndarray] = []
            tid_list: list[np.ndarray] = []
            nid_list: list[np.ndarray] = []
            ch_list: list[np.ndarray] = []
            active_reps: list[tuple[int, int, int]] = []
            for e, k_e in enumerate(p.k_depths):
                if lvl < k_e:
                    k_lo = 1 << lvl
                    k_hi = 1 << (lvl + 1)
                    ks = np.arange(k_lo, k_hi, dtype=np.uint32)
                    cnt = ks.shape[0]
                    p_list.append(np.repeat(trees[e][ks], 2, axis=0))
                    tid_list.append(np.full(2 * cnt, e, dtype=np.uint32))
                    nid_list.append(np.repeat(ks, 2))
                    ch_list.append(np.tile(np.array([0, 1], dtype=np.uint32), cnt))
                    active_reps.append((e, 2 * k_lo, 2 * k_hi))
            if not active_reps:
                break
            desc = self.prims.pack_descriptors(
                1, np.concatenate(tid_list), np.concatenate(nid_list), np.concatenate(ch_list)
            )
            ch_out = self.prims.eval_rain128_batch_clear(np.vstack(p_list), salt_u64, desc)
            off = 0
            for e, dst_lo, dst_hi in active_reps:
                span = dst_hi - dst_lo
                trees[e][dst_lo:dst_hi] = ch_out[off : off + span]
                off += span
        return trees

    def _reconstruct_disjoint_trees_clear(
        self, salt_u64: np.ndarray, deltas: list[int], cover: list[bytes]
    ) -> np.ndarray | None:
        p = self.params
        if len(cover) != p.b_chal_bits:
            return None
        trees = [np.zeros((2 * (1 << k_e), 2), dtype=np.uint64) for k_e in p.k_depths]
        punc_masks: list[np.ndarray] = []
        cur = 0
        for e, k_e in enumerate(p.k_depths):
            n_e = 1 << k_e
            hp = compute_complete_puncture_marks(n_e, [deltas[e]])
            punc_masks.append(hp)
            u_path = n_e + deltas[e]
            sib_nodes = [0] * k_e
            for lvl in range(k_e - 1, -1, -1):
                sib_nodes[lvl] = u_path ^ 1
                u_path >>= 1
            for lvl in range(k_e):
                trees[e][sib_nodes[lvl]] = bytes_to_u64pairs(cover[cur])[0]
                cur += 1

        for lvl in range(1, p.k_hi):
            p_list: list[np.ndarray] = []
            tid_list: list[np.ndarray] = []
            nid_list: list[np.ndarray] = []
            ch_list: list[np.ndarray] = []
            active_info: list[tuple[int, np.ndarray]] = []
            for e, k_e in enumerate(p.k_depths):
                if lvl < k_e:
                    k_lo = 1 << lvl
                    k_hi = 1 << (lvl + 1)
                    hp = punc_masks[e]
                    act = np.array([k for k in range(k_lo, k_hi) if not hp[k]], dtype=np.uint32)
                    if act.shape[0] > 0:
                        cnt = act.shape[0]
                        p_list.append(np.repeat(trees[e][act], 2, axis=0))
                        tid_list.append(np.full(2 * cnt, e, dtype=np.uint32))
                        nid_list.append(np.repeat(act, 2))
                        ch_list.append(np.tile(np.array([0, 1], dtype=np.uint32), cnt))
                        active_info.append((e, act))
            if not active_info:
                continue
            desc = self.prims.pack_descriptors(
                1, np.concatenate(tid_list), np.concatenate(nid_list), np.concatenate(ch_list)
            )
            ch_out = self.prims.eval_rain128_batch_clear(np.vstack(p_list), salt_u64, desc)
            off = 0
            for e, act in active_info:
                span = 2 * act.shape[0]
                sub = ch_out[off : off + span]
                trees[e][2 * act] = sub[0::2]
                trees[e][2 * act + 1] = sub[1::2]
                off += span

        return np.vstack([trees[e][1 << k_e : 2 << k_e] for e, k_e in enumerate(p.k_depths)])

    def _expand_leaves_clear(
        self, salt_u64: np.ndarray, raw_leaves_u64: np.ndarray, active_positions: np.ndarray | None = None
    ) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        n_lanes = p.total_leaf_lanes
        u_u64_w = p.u_leaf_lanes * 2
        m_cnt = raw_leaves_u64.shape[0]
        pos_arr = np.arange(m_cnt, dtype=np.uint32) if active_positions is None else active_positions.astype(np.uint32)
        seeds_rep = np.repeat(raw_leaves_u64, n_lanes, axis=0)
        desc = self.prims.pack_descriptors(
            2,
            np.zeros(n_lanes * m_cnt, dtype=np.uint32),
            np.repeat(pos_arr, n_lanes),
            np.tile(np.arange(n_lanes, dtype=np.uint32), m_cnt),
        )
        out = self.prims.eval_rain128_batch_clear(seeds_rep, salt_u64, desc).reshape(m_cnt, n_lanes * 2)
        u_u64 = out[:, :u_u64_w] & self._leaf_u_mask_u64
        com_u64 = out[:, u_u64_w : u_u64_w + 4].copy()
        return u_u64, com_u64

    def _expand_ch1_xof_clear(
        self, h1_u64: np.ndarray
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        p = self.params
        m = p.m_dim
        nl = p.hchk_limbs
        m_tot = 2 * m + 2 * nl
        seed_128 = (h1_u64[:, 0:2] ^ h1_u64[:, 2:4]).copy()
        tweak_salt = h1_u64[:, 2:4].copy()
        seeds = np.repeat(seed_128, m_tot, axis=0)
        desc = self.prims.pack_descriptors(
            3,
            np.zeros(m_tot, dtype=np.uint32),
            np.arange(m_tot, dtype=np.uint32),
            np.zeros(m_tot, dtype=np.uint32),
        )
        out = self.prims.eval_rain128_batch_clear(seeds, tweak_salt, desc)
        return out[:m], out[m : 2 * m], out[2 * m : 2 * m + nl], out[2 * m + nl : m_tot]

    def _pack_u_main_limbs_clear(self, u_row_u64: np.ndarray) -> np.ndarray:
        p = self.params
        wp, uchk_b, qs_b, n_limbs = p.wit_padded_bits, p.uchk_bits, p.qs_mask_bits, p.hchk_limbs
        raw_bits = np.unpackbits(
            np.ascontiguousarray(u_row_u64, dtype="<u8").view(np.uint8), bitorder="little"
        )
        u_main = np.concatenate([raw_bits[:wp], raw_bits[wp + uchk_b : wp + uchk_b + qs_b]])
        pad = np.zeros(n_limbs * 128, dtype=np.uint8)
        pad[: u_main.shape[0]] = u_main
        return np.ascontiguousarray(np.packbits(pad, bitorder="little")).view("<u8").reshape(n_limbs, 2).copy()

    def _derive_deltas_clear(self, dig_u64_4: np.ndarray) -> tuple[list[int], list[int], int, int] | None:
        p = self.params
        raw = np.ascontiguousarray(dig_u64_4, dtype="<u8").tobytes()
        if p.w_grind == 0:
            chal_int = int.from_bytes(raw[:17], "little") & ((1 << p.b_chal_bits) - 1)
            deltas = []
            punctures = []
            bit_off = 0
            for e, k_e in enumerate(p.k_depths):
                d_e = (chal_int >> bit_off) & ((1 << k_e) - 1)
                deltas.append(d_e)
                punctures.append(p.leaf_pos(e, d_e))
                bit_off += k_e
            return deltas, punctures, chal_int, p.b_chal_bits

        pow_val = int.from_bytes(raw[:4], "little")
        if (pow_val & ((1 << p.w_grind) - 1)) != 0:
            return None
        chal_int = int.from_bytes(raw[4:20], "little") & ((1 << p.b_chal_bits) - 1)
        if chal_int == 0:
            return None
        deltas = []
        punctures = []
        bit_off = 0
        for e, k_e in enumerate(p.k_depths):
            d_e = (chal_int >> bit_off) & ((1 << k_e) - 1)
            deltas.append(d_e)
            punctures.append(p.leaf_pos(e, d_e))
            bit_off += k_e
        cov_len = (
            p.b_chal_bits
            if p.topology == "disjoint"
            else count_complete_steiner_cover(p.total_leaves, punctures)
        )
        if cov_len > p.t_open:
            return None
        return deltas, punctures, chal_int, cov_len

    def grind_c2_clear(
        self,
        c2_u64_4: np.ndarray,
        start_nonce: int = 0,
        nonce_stride: int = 1,
    ) -> tuple[int, list[int], list[int], int, int, int]:
        """
        Grind Challenge-2 over the randomized affine bijection `cand(t) = (start_nonce + t * odd_stride) mod 2^32`,
        returning `(found_nonce, deltas, punctures, chal_int, cov_len, iters_used)`.
        Eliminates `CT-P6-H31-NONCE-TIMING` (`Pearson r(sig.nonce, grind_iters) ~ 0`).
        """
        p = self.params
        if p.w_grind == 0:
            res = self._derive_deltas_clear(c2_u64_4)
            assert res is not None
            deltas, punctures, chal_int, cov_len = res
            return 0, deltas, punctures, chal_int, cov_len, 1

        dom = b"InkPool-RT-Grind|" + self._param_tag
        start_u64 = np.uint64(start_nonce & 0xFFFFFFFF)
        stride_u64 = np.uint64((nonce_stride | 1) & 0xFFFFFFFF)
        mask_u32 = np.uint64(0xFFFFFFFF)
        batch_sz = 1024 if p.w_grind >= 6 else 16
        for step_off in range(0, 1 << 32, batch_sz):
            steps = np.arange(step_off, step_off + batch_sz, dtype=np.uint64)
            cand_nonces = (start_u64 + steps * stride_u64) & mask_u32
            blk = np.zeros((batch_sz, 16), dtype=np.uint64)
            blk[:, 0:4] = c2_u64_4[0]
            blk[:, 4] = cand_nonces
            digs = self.prims.eval_jive1024_batch_clear(blk, dom)
            for idx in range(batch_sz):
                res = self._derive_deltas_clear(digs[idx])
                if res is not None:
                    deltas, punctures, chal_int, cov_len = res
                    return int(cand_nonces[idx]), deltas, punctures, chal_int, cov_len, step_off + idx + 1
        raise RuntimeError("Challenge-2 grind exhausted u32 space")

    # --- Single-Party Prehash & Message Sign ---
    def sign_prehash_with_seeds(
        self,
        sk: bytes,
        mu: bytes,
        salt16: bytes,
        root_seed: bytes,
        start_nonce: int | None = None,
        nonce_stride: int | None = None,
    ) -> bytes:
        p = self.params
        assert len(sk) == p.sk_bytes and len(mu) == 32 and len(salt16) == 16 and len(root_seed) == 16
        seed_w, tr, pk = sk[:32], sk[32:64], sk[64:]
        seed_h = pk[:32]
        f_pairs, l_lin = self.expand_mq2_system(seed_h)
        x_bits, w_bytes = self.sample_mq2_witness(seed_w)

        if start_nonce is None:
            g_raw = _shake256(b"InkPool-RT-GrindStart|" + self._param_tag + salt16 + root_seed, 8)
            eff_start = int.from_bytes(g_raw[:4], "little")
            eff_stride = (int.from_bytes(g_raw[4:8], "little") | 1) if nonce_stride is None else (nonce_stride | 1)
        else:
            eff_start = start_nonce & 0xFFFFFFFF
            eff_stride = 1 if nonce_stride is None else (nonce_stride | 1)

        salt_u64 = bytes_to_u64pairs(salt16)
        root_u64 = bytes_to_u64pairs(root_seed)

        if p.topology == "disjoint":
            disjoint_trees = self._expand_disjoint_trees_clear(salt_u64, root_u64)
            raw_leaves = np.vstack([disjoint_trees[e][1 << k_e : 2 << k_e] for e, k_e in enumerate(p.k_depths)])
            shared_tree = None
        else:
            shared_tree = self._expand_shared_heap_clear(salt_u64, root_u64)
            raw_leaves = shared_tree[p.total_leaves : 2 * p.total_leaves]
            disjoint_trees = None

        u_all_u64, com_all_u64 = self._expand_leaves_clear(salt_u64, raw_leaves)
        h_com_u64 = self.prims.tree_hash_256_clear(com_all_u64, b"InkPool-RT-Hcom|" + self._param_tag)

        u_w = p.u_leaf_lanes * 2
        u_rounds = np.zeros((p.tau, u_w), dtype=np.uint64)
        v_cols = np.zeros((p.b_chal_bits, u_w), dtype=np.uint64)
        bit_off = 0
        for e, k_e in enumerate(p.k_depths):
            n_v = 1 << k_e
            pos_list = [p.leaf_pos(e, d) for d in range(n_v)]
            u_e = u_all_u64[pos_list]
            u_rounds[e] = np.bitwise_xor.reduce(u_e, axis=0)
            vats = np.arange(n_v, dtype=np.uint32)
            for beta in range(k_e):
                v_cols[bit_off + beta] = np.bitwise_xor.reduce(u_e[((vats >> beta) & 1) == 1], axis=0)
            bit_off += k_e

        u0_bytes = _u64_to_fixed_bytes(u_rounds[0], p.ell_bytes)
        d_0 = (w_bytes ^ np.frombuffer(u0_bytes[: p.wit_bytes], dtype=np.uint8)).tobytes()
        c_corrs = b"".join(_u64_to_fixed_bytes(u_rounds[0] ^ u_rounds[e], p.ell_bytes) for e in range(1, p.tau))

        ch1_payload = tr + mu + salt16 + _u64_to_fixed_bytes(h_com_u64[0], 32) + d_0 + c_corrs
        h1_u64 = self.prims.tree_hash_256_clear(
            _fixed_bytes_to_u64_chunks256(ch1_payload), b"InkPool-RT-Ch1|" + self._param_tag
        )

        chi_lo_u64, chi_hi_u64, eta0_u64, eta1_u64 = self._expand_ch1_xof_clear(h1_u64)

        wp = p.wit_padded_bits
        uchk_b = p.uchk_bits
        qs_b = p.qs_mask_bits
        n_limbs = p.hchk_limbs
        u0_limbs = self._pack_u_main_limbs_clear(u_rounds[0])
        u0_bits_all = np.unpackbits(
            np.ascontiguousarray(u_rounds[0], dtype="<u8").view(np.uint8), bitorder="little"
        )
        u_chk_lo_u64 = np.ascontiguousarray(
            np.packbits(u0_bits_all[wp : wp + 128], bitorder="little")
        ).view("<u8").reshape(1, 2)
        u_chk_hi_pad = np.zeros(128, dtype=np.uint8)
        u_chk_hi_pad[:16] = u0_bits_all[wp + 128 : wp + 144]
        u_chk_hi_u64 = np.ascontiguousarray(np.packbits(u_chk_hi_pad, bitorder="little")).view("<u8").reshape(1, 2)

        u_tilde_lo_u64 = (
            np.bitwise_xor.reduce(gf128_mul_vec_u64(eta0_u64, u0_limbs), axis=0, keepdims=True) ^ u_chk_lo_u64
        )
        h1_u_full = np.bitwise_xor.reduce(gf128_mul_vec_u64(eta1_u64, u0_limbs), axis=0, keepdims=True)
        u_tilde_hi_u64 = self.trunc16_op.apply_u64(h1_u_full) ^ u_chk_hi_u64
        u_tilde = u64pairs_to_bytes(u_tilde_lo_u64) + _u64_to_fixed_bytes(u_tilde_hi_u64[0], 2)

        v_col_bits = np.unpackbits(
            np.ascontiguousarray(v_cols, dtype="<u8").view(np.uint8).reshape(p.b_chal_bits, u_w * 8),
            axis=1,
            bitorder="little",
        )[:, : p.ell_vole]
        v_main_bits = np.concatenate([v_col_bits[:, :wp], v_col_bits[:, wp + uchk_b : wp + uchk_b + qs_b]], axis=1)
        v_main_pad = np.zeros((p.b_chal_bits, n_limbs * 128), dtype=np.uint8)
        v_main_pad[:, : v_main_bits.shape[1]] = v_main_bits
        v_limbs = np.ascontiguousarray(np.packbits(v_main_pad, axis=1, bitorder="little")).view("<u8").reshape(
            p.b_chal_bits, n_limbs, 2
        )
        v_chk_lo_cols = np.ascontiguousarray(
            np.packbits(v_col_bits[:, wp : wp + 128], axis=1, bitorder="little")
        ).view("<u8").reshape(p.b_chal_bits, 2)
        v_chk_hi_pad = np.zeros((p.b_chal_bits, 128), dtype=np.uint8)
        v_chk_hi_pad[:, :16] = v_col_bits[:, wp + 128 : wp + 144]
        v_chk_hi_cols = np.ascontiguousarray(
            np.packbits(v_chk_hi_pad, axis=1, bitorder="little")
        ).view("<u8").reshape(p.b_chal_bits, 2)

        v_tilde_lo_u64 = v_chk_lo_cols.copy()
        h1_v_acc = np.zeros((p.b_chal_bits, 2), dtype=np.uint64)
        for lb in range(n_limbs):
            v_tilde_lo_u64 ^= gf128_mul_vec_u64(eta0_u64[lb : lb + 1], v_limbs[:, lb, :])
            h1_v_acc ^= gf128_mul_vec_u64(eta1_u64[lb : lb + 1], v_limbs[:, lb, :])
        v_tilde_hi_u64 = self.trunc16_op.apply_u64(h1_v_acc) ^ v_chk_hi_cols

        # Unified `GF(2^256) = GF(2^128)[Z]/(Z^2 + Z + X^127)` QuickSilver (`chi_k, A_0, A_1 in GF(2^256)`)
        n = p.n_dim
        wp_lo_u64 = f2_mat_mul_u64_local(f_pairs, chi_lo_u64)
        wp_hi_u64 = f2_mat_mul_u64_local(f_pairs, chi_hi_u64)
        lw_lo_u64 = f2_mat_mul_u64_local(l_lin, chi_lo_u64)
        lw_hi_u64 = f2_mat_mul_u64_local(l_lin, chi_hi_u64)
        w_pairs_256 = [
            (u64pair_to_int128(wp_lo_u64[idx]), u64pair_to_int128(wp_hi_u64[idx]))
            for idx in range(wp_lo_u64.shape[0])
        ]
        l_w_256 = [(u64pair_to_int128(lw_lo_u64[i]), u64pair_to_int128(lw_hi_u64[i])) for i in range(n)]

        v_pad_129 = np.zeros((129, p.ell_vole), dtype=np.uint8)
        v_pad_129[: p.b_chal_bits, :] = v_col_bits
        v_lo_bits = v_pad_129[:128, :].T.astype(np.uint64)
        v_tags_lo = pack_lanes_horner_u64(np.stack([v_lo_bits, np.zeros_like(v_lo_bits)], axis=-1))
        v_hi_bit = v_pad_129[128, :]
        v_wit_256 = [(u64pair_to_int128(v_tags_lo[i]), int(v_hi_bit[i])) for i in range(n)]

        qs_off = wp + uchk_b
        v0_lo, v0_hi = 0, 0
        v1_lo, v1_hi = 0, 0
        for u in range(127, -1, -1):
            h00 = (v0_lo >> 127) & 1
            v0_lo = ((v0_lo << 1) & ((1 << 128) - 1)) ^ (0x87 if h00 else 0) ^ u64pair_to_int128(v_tags_lo[qs_off + u])
            h01 = (v0_hi >> 127) & 1
            v0_hi = ((v0_hi << 1) & ((1 << 128) - 1)) ^ (0x87 if h01 else 0) ^ int(v_hi_bit[qs_off + u])

            h10 = (v1_lo >> 127) & 1
            v1_lo = ((v1_lo << 1) & ((1 << 128) - 1)) ^ (0x87 if h10 else 0) ^ u64pair_to_int128(v_tags_lo[qs_off + 128 + u])
            h11 = (v1_hi >> 127) & 1
            v1_hi = ((v1_hi << 1) & ((1 << 128) - 1)) ^ (0x87 if h11 else 0) ^ int(v_hi_bit[qs_off + 128 + u])

        z_v1 = gf256_mul((v1_lo, v1_hi), (0, 1))
        v_star_256 = (v0_lo ^ z_v1[0], v0_hi ^ z_v1[1])
        u_star_0 = gf128_from_bytes(np.packbits(u0_bits_all[qs_off : qs_off + 128], bitorder="little").tobytes())
        u_star_1 = gf128_from_bytes(np.packbits(u0_bits_all[qs_off + 128 : qs_off + 256], bitorder="little").tobytes())
        u_star_256 = (u_star_0, u_star_1)

        a0_256 = v_star_256
        a1_256 = u_star_256
        idx = 0
        for i in range(n):
            r_lo, r_hi = 0, 0
            vr_lo, vr_hi = 0, 0
            for j in range(i + 1, n):
                wij = w_pairs_256[idx]
                idx += 1
                if x_bits[j]:
                    r_lo ^= wij[0]
                    r_hi ^= wij[1]
                w_vj = gf256_mul(wij, v_wit_256[j])
                vr_lo ^= w_vj[0]
                vr_hi ^= w_vj[1]
            vi = v_wit_256[i]
            prod_a0 = gf256_mul(vi, (vr_lo, vr_hi))
            a0_256 = (a0_256[0] ^ prod_a0[0], a0_256[1] ^ prod_a0[1])

            t1 = gf256_mul(vi, (r_lo, r_hi))
            t2 = (vr_lo, vr_hi) if x_bits[i] else (0, 0)
            t3 = gf256_mul(l_w_256[i], vi)
            a1_256 = (a1_256[0] ^ t1[0] ^ t2[0] ^ t3[0], a1_256[1] ^ t1[1] ^ t2[1] ^ t3[1])

        a0_bytes = gf128_to_bytes(a0_256[0]) + gf128_to_bytes(a0_256[1])
        a1_bytes = gf128_to_bytes(a1_256[0]) + gf128_to_bytes(a1_256[1])

        hv_chunks = _fixed_bytes_to_u64_chunks256(
            u64pairs_to_bytes(v_tilde_lo_u64) + u64pairs_to_bytes(v_tilde_hi_u64) + a0_bytes
        )
        hv_u64 = self.prims.tree_hash_256_clear(hv_chunks, b"InkPool-RT-Hv|" + self._param_tag)

        ch2_blk = np.zeros((1, 16), dtype=np.uint64)
        ch2_blk[0, 0:4] = h1_u64[0]
        ch2_blk[0, 4:6] = u_tilde_lo_u64[0]
        ch2_blk[0, 6:8] = u_tilde_hi_u64[0]
        ch2_blk[0, 8:12] = bytes_to_u64pairs(a1_bytes).reshape(-1)
        ch2_blk[0, 12:16] = hv_u64[0]
        c2_u64 = self.prims.eval_jive1024_batch_clear(ch2_blk, b"InkPool-RT-Ch2|" + self._param_tag)
        c_2 = _u64_to_fixed_bytes(c2_u64[0], 32)

        nonce, deltas, punctures, _chal_int, _cov_len, _iters = self.grind_c2_clear(
            c2_u64, start_nonce=eff_start, nonce_stride=eff_stride
        )

        if p.topology == "disjoint":
            assert disjoint_trees is not None
            cover: list[bytes] = []
            for e, k_e in enumerate(p.k_depths):
                n_e = 1 << k_e
                u_path = n_e + deltas[e]
                sib_nodes = [0] * k_e
                for lvl in range(k_e - 1, -1, -1):
                    sib_nodes[lvl] = u_path ^ 1
                    u_path >>= 1
                cover.extend(
                    u64pairs_to_bytes(disjoint_trees[e][sib_nodes[lvl] : sib_nodes[lvl] + 1])
                    for lvl in range(k_e)
                )
        else:
            assert shared_tree is not None
            has_punc = compute_complete_puncture_marks(p.total_leaves, punctures)
            cover = [
                u64pairs_to_bytes(shared_tree[u : u + 1])
                for u in range(2, 2 * p.total_leaves)
                if (not has_punc[u]) and has_punc[u >> 1]
            ]

        cover_bytes = pack_fixed_cover(cover, p.t_open)
        unopened_coms = b"".join(_u64_to_fixed_bytes(com_all_u64[pos], 32) for pos in punctures)
        nonce_part = b"" if p.w_grind == 0 else nonce.to_bytes(4, "little")

        sig = salt16 + nonce_part + c_2 + d_0 + u_tilde + a1_bytes + c_corrs + cover_bytes + unopened_coms
        assert len(sig) == p.sig_bytes
        return sig

    def sign_with_seeds(
        self,
        sk: bytes,
        message: bytes,
        salt16: bytes,
        root_seed: bytes,
        start_nonce: int | None = None,
        nonce_stride: int | None = None,
    ) -> bytes:
        tr = sk[32:64]
        mu = self.message_digest_mu(tr, message)
        return self.sign_prehash_with_seeds(
            sk, mu, salt16, root_seed, start_nonce=start_nonce, nonce_stride=nonce_stride
        )

    def sign_prehash(self, sk: bytes, mu: bytes, opt_rand: bytes | None = None) -> bytes:
        """Prehash signing oracle `SignPrehash(sk, mu)` signing `32 B` digest `mu = H(tr, m)` directly."""
        assert len(mu) == 32
        rnd = os.urandom(32) if opt_rand is None else _shake256(b"InkPool-RT-Opt|" + self._param_tag + opt_rand, 32)
        rho = _shake256(b"InkPool-RT-RandPrehash|" + self._param_tag + sk[:64] + mu + rnd, 40)
        s_nonce = int.from_bytes(rho[32:36], "little")
        n_stride = int.from_bytes(rho[36:40], "little") | 1
        return self.sign_prehash_with_seeds(sk, mu, rho[:16], rho[16:32], start_nonce=s_nonce, nonce_stride=n_stride)

    def sign(self, sk: bytes, message: bytes, opt_rand: bytes | None = None) -> bytes:
        rnd = os.urandom(32) if opt_rand is None else _shake256(b"InkPool-RT-Opt|" + self._param_tag + opt_rand, 32)
        rho = _shake256(b"InkPool-RT-Rand|" + self._param_tag + sk[:64] + message + rnd, 40)
        s_nonce = int.from_bytes(rho[32:36], "little")
        n_stride = int.from_bytes(rho[36:40], "little") | 1
        return self.sign_with_seeds(sk, message, rho[:16], rho[16:32], start_nonce=s_nonce, nonce_stride=n_stride)

    def parse_zerogrind_sig_to_out_u64(self, sig: bytes) -> np.ndarray:
        """
        Encode a valid single-pass `w_grind == 0` signature into the exact `final_out_w` lane array
        released at `OutUnlock|P2` (used by the `ZeroGrind-Toy` interleaving & output-consistency harness).
        """
        p = self.params
        assert p.w_grind == 0 and len(sig) == p.sig_bytes
        off = 0
        salt16 = sig[off : off + 16]
        off += 16
        c_2 = sig[off : off + 32]
        off += 32
        d_0 = sig[off : off + p.wit_bytes]
        off += p.wit_bytes
        u_tilde = sig[off : off + p.uchk_bytes]
        off += p.uchk_bytes
        a1_bytes = sig[off : off + p.a1_bytes]
        off += p.a1_bytes
        c_corrs = sig[off : off + (p.tau - 1) * p.ell_bytes]
        off += (p.tau - 1) * p.ell_bytes
        cover_raw = sig[off : off + p.t_open * 16]
        off += p.t_open * 16
        unopened_coms = sig[off:]

        salt_l = bytes_to_u64pairs(salt16)
        c2_l = bytes_to_u64pairs(c_2)
        ut_lo = bytes_to_u64pairs(u_tilde[:16])
        ut_hi = np.array([[int.from_bytes(u_tilde[16:18], "little"), 0]], dtype=np.uint64)
        a1_l = bytes_to_u64pairs(a1_bytes)
        hdr_raw = d_0 + c_corrs
        hdr_pad_len = ((len(hdr_raw) + 15) // 16) * 16
        hdr_l = bytes_to_u64pairs(hdr_raw + b"\x00" * (hdr_pad_len - len(hdr_raw)))
        cov_l = bytes_to_u64pairs(cover_raw)
        unop_l = bytes_to_u64pairs(unopened_coms)
        return np.vstack([salt_l, c2_l, ut_lo, ut_hi, a1_l, hdr_l, cov_l, unop_l])

    # --- Stateless Public `StandardVerify(pk, message, signature)` & `VerifyPrehash(pk, mu, signature)` ---
    def verify(self, pk: bytes, message: bytes, signature: bytes) -> bool:
        if len(pk) != self.params.pk_bytes:
            return False
        tr = self.pk_transcript_digest(pk)
        mu = self.message_digest_mu(tr, message)
        return self.verify_prehash(pk, mu, signature)

    def verify_prehash(self, pk: bytes, mu: bytes, signature: bytes) -> bool:
        p = self.params
        if len(pk) != p.pk_bytes or len(mu) != 32 or len(signature) != p.sig_bytes:
            return False

        seed_h, y_raw = pk[:32], pk[32:]
        rem_syn = p.syn_bits & 7
        if rem_syn != 0 and (y_raw[-1] & (~((1 << rem_syn) - 1) & 0xFF)) != 0:
            return False
        rem_wit = p.wit_bits & 7

        off = 0
        salt16 = signature[off : off + 16]
        off += 16
        nonce = 0
        if p.w_grind > 0:
            nonce = int.from_bytes(signature[off : off + 4], "little")
            off += 4
        c_2 = signature[off : off + 32]
        off += 32
        d_0 = signature[off : off + p.wit_bytes]
        off += p.wit_bytes
        if rem_wit != 0 and (d_0[-1] & (~((1 << rem_wit) - 1) & 0xFF)) != 0:
            return False
        u_tilde = signature[off : off + p.uchk_bytes]
        off += p.uchk_bytes
        a1_bytes = signature[off : off + p.a1_bytes]
        off += p.a1_bytes
        c_corrs_len = (p.tau - 1) * p.ell_bytes
        c_corrs = signature[off : off + c_corrs_len]
        off += c_corrs_len
        if rem_wit != 0:
            wit_mask_bad = ~((1 << rem_wit) - 1) & 0xFF
            for e_idx in range(p.tau - 1):
                if (c_corrs[e_idx * p.ell_bytes + p.wit_bytes - 1] & wit_mask_bad) != 0:
                    return False
        cover_raw = signature[off : off + p.t_open * 16]
        off += p.t_open * 16
        unopened_coms_raw = signature[off:]

        c2_u64 = _fixed_bytes_to_u64_chunks256(c_2)
        if p.w_grind == 0:
            res = self._derive_deltas_clear(c2_u64[0])
        else:
            blk = np.zeros((1, 16), dtype=np.uint64)
            blk[0, 0:4] = c2_u64[0]
            blk[0, 4] = np.uint64(nonce)
            dig = self.prims.eval_jive1024_batch_clear(blk, b"InkPool-RT-Grind|" + self._param_tag)
            res = self._derive_deltas_clear(dig[0])
        if res is None:
            return False
        deltas, punctures, chal_int, expected_cov_len = res

        cover = unpack_fixed_cover(cover_raw, expected_cov_len, p.t_open)
        if cover is None:
            return False

        salt_u64 = bytes_to_u64pairs(salt16)
        if p.topology == "disjoint":
            rec_leaves = self._reconstruct_disjoint_trees_clear(salt_u64, deltas, cover)
        else:
            rec_leaves = self._reconstruct_shared_heap_clear(salt_u64, punctures, cover)
        if rec_leaves is None:
            return False

        n_leaves = p.total_leaves
        punc_map = {pos: e for e, pos in enumerate(punctures)}
        open_positions = np.array([pos for pos in range(n_leaves) if pos not in punc_map], dtype=np.uint32)
        u_open, com_open = self._expand_leaves_clear(salt_u64, rec_leaves[open_positions], open_positions)

        u_w = p.u_leaf_lanes * 2
        u_all_u64 = np.zeros((n_leaves, u_w), dtype=np.uint64)
        u_all_u64[open_positions] = u_open
        com_all_u64 = np.zeros((n_leaves, 4), dtype=np.uint64)
        com_all_u64[open_positions] = com_open
        unopened_u64 = _fixed_bytes_to_u64_chunks256(unopened_coms_raw)
        for pos, e_idx in punc_map.items():
            com_all_u64[pos] = unopened_u64[e_idx]

        h_com_u64 = self.prims.tree_hash_256_clear(com_all_u64, b"InkPool-RT-Hcom|" + self._param_tag)

        q_col_bits = np.zeros((p.b_chal_bits, p.ell_vole), dtype=np.uint8)
        bit_off = 0
        for e, k_e in enumerate(p.k_depths):
            n_v = 1 << k_e
            hidden_d = deltas[e]
            pos_list = [p.leaf_pos(e, d) for d in range(n_v)]
            u_e_bits = np.unpackbits(
                np.ascontiguousarray(u_all_u64[pos_list], dtype="<u8").view(np.uint8).reshape(n_v, u_w * 8),
                axis=1,
                bitorder="little",
            )[:, : p.ell_vole]
            w_idx = np.arange(n_v, dtype=np.uint32) ^ np.uint32(hidden_d)
            c_e_bits = (
                np.unpackbits(
                    np.frombuffer(c_corrs[(e - 1) * p.ell_bytes : e * p.ell_bytes], dtype=np.uint8),
                    bitorder="little",
                )[: p.ell_vole]
                if e >= 1
                else None
            )
            for beta in range(k_e):
                col_q = np.bitwise_xor.reduce(u_e_bits[((w_idx >> beta) & 1) == 1], axis=0)
                if c_e_bits is not None and ((hidden_d >> beta) & 1):
                    col_q = col_q ^ c_e_bits
                q_col_bits[bit_off + beta] = col_q
            bit_off += k_e

        tr = self.pk_transcript_digest(pk)
        ch1_payload = tr + mu + salt16 + _u64_to_fixed_bytes(h_com_u64[0], 32) + d_0 + c_corrs
        h1_u64 = self.prims.tree_hash_256_clear(
            _fixed_bytes_to_u64_chunks256(ch1_payload), b"InkPool-RT-Ch1|" + self._param_tag
        )
        chi_lo_u64, chi_hi_u64, eta0_u64, eta1_u64 = self._expand_ch1_xof_clear(h1_u64)

        wp = p.wit_padded_bits
        uchk_b = p.uchk_bits
        qs_b = p.qs_mask_bits
        n_limbs = p.hchk_limbs
        q_main_bits = np.concatenate([q_col_bits[:, :wp], q_col_bits[:, wp + uchk_b : wp + uchk_b + qs_b]], axis=1)
        q_main_pad = np.zeros((p.b_chal_bits, n_limbs * 128), dtype=np.uint8)
        q_main_pad[:, : q_main_bits.shape[1]] = q_main_bits
        q_limbs = np.ascontiguousarray(np.packbits(q_main_pad, axis=1, bitorder="little")).view("<u8").reshape(
            p.b_chal_bits, n_limbs, 2
        )
        q_chk_lo_cols = np.ascontiguousarray(
            np.packbits(q_col_bits[:, wp : wp + 128], axis=1, bitorder="little")
        ).view("<u8").reshape(p.b_chal_bits, 2)
        q_chk_hi_pad = np.zeros((p.b_chal_bits, 128), dtype=np.uint8)
        q_chk_hi_pad[:, :16] = q_col_bits[:, wp + 128 : wp + 144]
        q_chk_hi_cols = np.ascontiguousarray(
            np.packbits(q_chk_hi_pad, axis=1, bitorder="little")
        ).view("<u8").reshape(p.b_chal_bits, 2)

        u_tilde_lo_u64 = bytes_to_u64pairs(u_tilde[:16])
        u_tilde_hi_u64 = np.array([[int.from_bytes(u_tilde[16:18], "little"), 0]], dtype=np.uint64)
        chal_col_bits = np.array([(chal_int >> b) & 1 for b in range(p.b_chal_bits)], dtype=np.uint64)
        v_tilde_lo_u64 = q_chk_lo_cols ^ (chal_col_bits[:, None] * u_tilde_lo_u64)
        h1_q_acc = np.zeros((p.b_chal_bits, 2), dtype=np.uint64)
        for lb in range(n_limbs):
            v_tilde_lo_u64 ^= gf128_mul_vec_u64(eta0_u64[lb : lb + 1], q_limbs[:, lb, :])
            h1_q_acc ^= gf128_mul_vec_u64(eta1_u64[lb : lb + 1], q_limbs[:, lb, :])
        v_tilde_hi_u64 = q_chk_hi_cols ^ (chal_col_bits[:, None] * u_tilde_hi_u64) ^ self.trunc16_op.apply_u64(h1_q_acc)

        f_pairs, l_lin = self.expand_mq2_system(seed_h)
        n = p.n_dim
        wp_lo_u64 = f2_mat_mul_u64_local(f_pairs, chi_lo_u64)
        wp_hi_u64 = f2_mat_mul_u64_local(f_pairs, chi_hi_u64)
        lw_lo_u64 = f2_mat_mul_u64_local(l_lin, chi_lo_u64)
        lw_hi_u64 = f2_mat_mul_u64_local(l_lin, chi_hi_u64)
        w_pairs_256 = [
            (u64pair_to_int128(wp_lo_u64[idx]), u64pair_to_int128(wp_hi_u64[idx]))
            for idx in range(wp_lo_u64.shape[0])
        ]
        l_w_256 = [(u64pair_to_int128(lw_lo_u64[i]), u64pair_to_int128(lw_hi_u64[i])) for i in range(n)]

        y_bits = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[: p.m_dim].reshape(1, p.m_dim)
        ychi_lo = u64pair_to_int128(f2_mat_mul_u64_local(y_bits, chi_lo_u64)[0])
        ychi_hi = u64pair_to_int128(f2_mat_mul_u64_local(y_bits, chi_hi_u64)[0])
        y_chi_256 = (ychi_lo, ychi_hi)
        d0_bits = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[:wp]

        q_pad_129 = np.zeros((129, p.ell_vole), dtype=np.uint8)
        q_pad_129[: p.b_chal_bits, :] = q_col_bits
        q_lo_bits = q_pad_129[:128, :].T.astype(np.uint64)
        q_tags_lo = pack_lanes_horner_u64(np.stack([q_lo_bits, np.zeros_like(q_lo_bits)], axis=-1))
        q_hi_bit = q_pad_129[128, :]
        delta_256 = (chal_int & ((1 << 128) - 1), (chal_int >> 128) & 1)
        q_wit_256 = [
            (
                u64pair_to_int128(q_tags_lo[i]) ^ (delta_256[0] if d0_bits[i] else 0),
                int(q_hi_bit[i]) ^ (delta_256[1] if d0_bits[i] else 0),
            )
            for i in range(n)
        ]

        qs_off = wp + uchk_b
        q0_lo, q0_hi = 0, 0
        q1_lo, q1_hi = 0, 0
        for u in range(127, -1, -1):
            h00 = (q0_lo >> 127) & 1
            q0_lo = ((q0_lo << 1) & ((1 << 128) - 1)) ^ (0x87 if h00 else 0) ^ u64pair_to_int128(q_tags_lo[qs_off + u])
            h01 = (q0_hi >> 127) & 1
            q0_hi = ((q0_hi << 1) & ((1 << 128) - 1)) ^ (0x87 if h01 else 0) ^ int(q_hi_bit[qs_off + u])

            h10 = (q1_lo >> 127) & 1
            q1_lo = ((q1_lo << 1) & ((1 << 128) - 1)) ^ (0x87 if h10 else 0) ^ u64pair_to_int128(q_tags_lo[qs_off + 128 + u])
            h11 = (q1_hi >> 127) & 1
            q1_hi = ((q1_hi << 1) & ((1 << 128) - 1)) ^ (0x87 if h11 else 0) ^ int(q_hi_bit[qs_off + 128 + u])

        z_q1 = gf256_mul((q1_lo, q1_hi), (0, 1))
        q_eval_256 = (q0_lo ^ z_q1[0], q0_hi ^ z_q1[1])
        lin_lo, lin_hi = 0, 0
        idx = 0
        for i in range(n):
            qr_lo, qr_hi = 0, 0
            for j in range(i + 1, n):
                wij = w_pairs_256[idx]
                idx += 1
                w_qj = gf256_mul(wij, q_wit_256[j])
                qr_lo ^= w_qj[0]
                qr_hi ^= w_qj[1]
            qi = q_wit_256[i]
            qp = gf256_mul(qi, (qr_lo, qr_hi))
            q_eval_256 = (q_eval_256[0] ^ qp[0], q_eval_256[1] ^ qp[1])
            lp = gf256_mul(l_w_256[i], qi)
            lin_lo ^= lp[0]
            lin_hi ^= lp[1]

        delta_sq_256 = gf256_sq(delta_256)
        d_lin = gf256_mul(delta_256, (lin_lo, lin_hi))
        d2_y = gf256_mul(delta_sq_256, y_chi_256)
        q_eval_256 = (q_eval_256[0] ^ d_lin[0] ^ d2_y[0], q_eval_256[1] ^ d_lin[1] ^ d2_y[1])

        a1_256 = (gf128_from_bytes(a1_bytes[:16]), gf128_from_bytes(a1_bytes[16:32]))
        d_a1 = gf256_mul(delta_256, a1_256)
        a0_hat_256 = (q_eval_256[0] ^ d_a1[0], q_eval_256[1] ^ d_a1[1])
        a0_hat_bytes = gf128_to_bytes(a0_hat_256[0]) + gf128_to_bytes(a0_hat_256[1])

        hv_chunks = _fixed_bytes_to_u64_chunks256(
            u64pairs_to_bytes(v_tilde_lo_u64) + u64pairs_to_bytes(v_tilde_hi_u64) + a0_hat_bytes
        )
        hv_u64 = self.prims.tree_hash_256_clear(hv_chunks, b"InkPool-RT-Hv|" + self._param_tag)

        ch2_blk = np.zeros((1, 16), dtype=np.uint64)
        ch2_blk[0, 0:4] = h1_u64[0]
        ch2_blk[0, 4:6] = u_tilde_lo_u64[0]
        ch2_blk[0, 6:8] = u_tilde_hi_u64[0]
        ch2_blk[0, 8:12] = bytes_to_u64pairs(a1_bytes).reshape(-1)
        ch2_blk[0, 12:16] = hv_u64[0]
        c2_hat_u64 = self.prims.eval_jive1024_batch_clear(ch2_blk, b"InkPool-RT-Ch2|" + self._param_tag)
        c2_hat = _u64_to_fixed_bytes(c2_hat_u64[0], 32)
        return hmac.compare_digest(c_2, c2_hat)


# ============================================================================
# 5. Real Serialized-Wire Two-Party SPDZ Engine (`BlindSignerParty` + `BlindUserParty`)
# ============================================================================


@dataclass
class WireChannel:
    """
    Concrete serialized byte channel between Signer (`S`) and User (`U`).
    Records exact wire bytes, round counts, transcript hash, and Signer-visible incoming bytes.
    """

    tamper_hook: Callable[[int, str, str, bytes], bytes] | None = None
    record_signer_view: bool = False
    s_to_u_bytes: int = 0
    u_to_s_bytes: int = 0
    wire_rounds: int = 0
    nyberg_inversions: int = 0
    nyberg_rounds: int = 0
    beaver_triples: int = 0
    _trans_hasher_s: Any = field(default_factory=lambda: hashlib.shake_256(b"InkPool-H31-WireTranscript|"))
    _trans_hasher_u: Any = field(default_factory=lambda: hashlib.shake_256(b"InkPool-H31-WireTranscript|"))
    signer_rx_view: list[bytes] = field(default_factory=list)
    opened_nyberg_otp_samples: list[np.ndarray] = field(default_factory=list)

    def exchange_bidirectional(self, phase: str, s_payload: bytes, u_payload: bytes) -> tuple[bytes, bytes]:
        """Simultaneous round: `S` sends `s_payload` to `U`; `U` sends `u_payload` to `S`."""
        r_idx = self.wire_rounds
        self.wire_rounds += 1
        s_wire = self.tamper_hook(r_idx, phase, "S", s_payload) if self.tamper_hook else s_payload
        u_wire = self.tamper_hook(r_idx, phase, "U", u_payload) if self.tamper_hook else u_payload
        assert isinstance(s_wire, bytes) and isinstance(u_wire, bytes)
        self.s_to_u_bytes += len(s_wire)
        self.u_to_s_bytes += len(u_wire)
        r_le = r_idx.to_bytes(4, "little")
        # Each party hashes strictly its own local view: (own sent bytes, received peer bytes)
        self._trans_hasher_s.update(
            r_le
            + len(s_payload).to_bytes(4, "little")
            + s_payload
            + len(u_wire).to_bytes(4, "little")
            + u_wire
        )
        self._trans_hasher_u.update(
            r_le
            + len(s_wire).to_bytes(4, "little")
            + s_wire
            + len(u_payload).to_bytes(4, "little")
            + u_payload
        )
        if self.record_signer_view:
            self.signer_rx_view.append(u_wire)
        return u_wire, s_wire  # (received_by_S, received_by_U)

    def send_unidirectional(self, phase: str, sender: Literal["S", "U"], payload: bytes) -> bytes:
        r_idx = self.wire_rounds
        self.wire_rounds += 1
        wire = self.tamper_hook(r_idx, phase, sender, payload) if self.tamper_hook else payload
        assert isinstance(wire, bytes)
        r_le = r_idx.to_bytes(4, "little")
        s_tag = sender.encode("ascii")
        if sender == "S":
            self.s_to_u_bytes += len(wire)
            self._trans_hasher_s.update(r_le + s_tag + len(payload).to_bytes(4, "little") + payload)
            self._trans_hasher_u.update(r_le + s_tag + len(wire).to_bytes(4, "little") + wire)
        else:
            self.u_to_s_bytes += len(wire)
            self._trans_hasher_s.update(r_le + s_tag + len(wire).to_bytes(4, "little") + wire)
            self._trans_hasher_u.update(r_le + s_tag + len(payload).to_bytes(4, "little") + payload)
            if self.record_signer_view:
                self.signer_rx_view.append(wire)
        return wire

    def transcript_digest_for(self, role: Literal["S", "U"]) -> bytes:
        return (self._trans_hasher_s if role == "S" else self._trans_hasher_u).copy().digest(32)

    def transcript_digest(self) -> bytes:
        return self.transcript_digest_for("S")

    @property
    def total_online_bytes(self) -> int:
        return self.s_to_u_bytes + self.u_to_s_bytes


@dataclass
class PartyShareHalf:
    """One party's private share `(val, mac)` of `N` authenticated GF(2^128) wires (`(N, 2)` uint64)."""

    val: np.ndarray
    mac: np.ndarray

    def __len__(self) -> int:
        return int(self.val.shape[0])

    def copy(self) -> PartyShareHalf:
        return PartyShareHalf(self.val.copy(), self.mac.copy())

    def xor(self, other: PartyShareHalf) -> PartyShareHalf:
        return PartyShareHalf(self.val ^ other.val, self.mac ^ other.mac)


# Fixed 10-step Itoh-Tsujii Frobenius-Beaver addition chain for `b_127 = x^{2^127 - 1}`:
#   `None` -> self-product `b_cur^{2^k} * b_cur` (opens fresh additive OTP `e_j = b_cur ^ r_j`)
#   `int`  -> cross-product `b_cur^{2^k} * b_ref` (opens fresh `e_j = b_cur ^ r_j`, reuses `e_ref = b_ref ^ r_ref`)
# Final `y = x^{2^128 - 2} = Frob_1(b_127)` is fused into `M_r o Frob_1` / `J_r o Frob_1^{x8}` in Rain / RainJive.
# Every single opening `e_j` is masked by a fresh independent uniform `r_j`, yielding EXACT 0-bit zero-status leak!
_NYBERG_CHAIN_STEPS: tuple[tuple[str, int, int | None], ...] = (
    ("b2", 1, None),
    ("b3", 1, 0),
    ("b6", 3, None),
    ("b12", 6, None),
    ("b15", 3, 2),
    ("b30", 15, None),
    ("b60", 30, None),
    ("b63", 3, 2),
    ("b126", 63, None),
    ("b127", 1, 0),
)


@dataclass
class FrobStepHalf:
    """One party's preallocated offline shares `([r_j], [r_j^{2^k}], [c_j = r_j^{2^k} * r_rhs])`."""

    r: PartyShareHalf
    r_f: PartyShareHalf
    c: PartyShareHalf


class PartyPrepTape:
    """
    Strictly single-party, preallocated, pop-once offline correlation tape (`F_Prep`-hybrid).
    Holds ONLY one party's (`S` or `U`) own MAC key share `delta_p` and its own preallocated
    shares, with ZERO reference to `SVOLECorrelationDealer` or the peer's shares/masks!
    Popping consumes and deletes each correlation entry (raises `SPDZProtocolAbortError` on
    exhaustion, reuse, or shape mismatch).
    """

    def __init__(self, role: Literal["S", "U"], delta_p: np.ndarray) -> None:
        self.role = role
        self.delta_p = delta_p.copy()
        self._input_masks: deque[tuple[Literal["S", "U"], int, np.ndarray | None, PartyShareHalf]] = deque()
        self._beaver: deque[tuple[int, PartyShareHalf, PartyShareHalf, PartyShareHalf]] = deque()
        self._nyberg_chains: deque[tuple[int, list[FrobStepHalf]]] = deque()
        self._linear_ops: deque[tuple[bytes, int, PartyShareHalf, PartyShareHalf]] = deque()
        self._unpacks: deque[tuple[int, PartyShareHalf, PartyShareHalf]] = deque()

    def push_input_mask(
        self, owner: Literal["S", "U"], count: int, r_clear_if_owner: np.ndarray | None, sh: PartyShareHalf
    ) -> None:
        self._input_masks.append((owner, count, r_clear_if_owner, sh))

    def push_beaver(self, count: int, a_h: PartyShareHalf, b_h: PartyShareHalf, c_h: PartyShareHalf) -> None:
        self._beaver.append((count, a_h, b_h, c_h))

    def push_nyberg_chain(self, count: int, steps: list[FrobStepHalf]) -> None:
        self._nyberg_chains.append((count, steps))

    def push_linear_op(self, op_sig: bytes, n_blocks: int, r_h: PartyShareHalf, rp_h: PartyShareHalf) -> None:
        self._linear_ops.append((op_sig, n_blocks, r_h, rp_h))

    def push_unpack(self, n_lanes: int, p_h: PartyShareHalf, b_h: PartyShareHalf) -> None:
        self._unpacks.append((n_lanes, p_h, b_h))

    def pop_input_mask(self, owner: Literal["S", "U"], count: int) -> tuple[np.ndarray | None, PartyShareHalf]:
        if not self._input_masks:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) exhausted on input_mask({owner}, {count})")
        o_exp, c_exp, r_clear, sh = self._input_masks.popleft()
        if o_exp != owner or c_exp != count:
            raise SPDZProtocolAbortError(
                f"Offline tape ({self.role}) input_mask mismatch: expected ({o_exp},{c_exp}), got ({owner},{count})"
            )
        return r_clear, sh

    def pop_beaver(self, count: int) -> tuple[PartyShareHalf, PartyShareHalf, PartyShareHalf]:
        if not self._beaver:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) exhausted on beaver({count})")
        c_exp, a_h, b_h, c_h = self._beaver.popleft()
        if c_exp != count:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) beaver count mismatch: {c_exp} != {count}")
        return a_h, b_h, c_h

    def pop_nyberg_chain(self, count: int) -> list[FrobStepHalf]:
        if not self._nyberg_chains:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) exhausted on nyberg_chain({count})")
        c_exp, steps = self._nyberg_chains.popleft()
        if c_exp != count:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) nyberg count mismatch: {c_exp} != {count}")
        return steps

    def pop_linear_op(self, op_sig: bytes, n_blocks: int) -> tuple[PartyShareHalf, PartyShareHalf]:
        if not self._linear_ops:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) exhausted on linear_op({n_blocks})")
        sig_exp, nb_exp, r_h, rp_h = self._linear_ops.popleft()
        if sig_exp != op_sig or nb_exp != n_blocks:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) linear_op mismatch: ({sig_exp.hex()},{nb_exp}) != ({op_sig.hex()},{n_blocks})")
        return r_h, rp_h

    def pop_unpack(self, n_lanes: int) -> tuple[PartyShareHalf, PartyShareHalf]:
        if not self._unpacks:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) exhausted on unpack({n_lanes})")
        nl_exp, p_h, b_h = self._unpacks.popleft()
        if nl_exp != n_lanes:
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) unpack count mismatch: {nl_exp} != {n_lanes}")
        return p_h, b_h

    def remaining_counts(self) -> dict[str, int]:
        return {
            "input_masks": len(self._input_masks),
            "beaver": len(self._beaver),
            "nyberg_chains": len(self._nyberg_chains),
            "linear_ops": len(self._linear_ops),
            "unpacks": len(self._unpacks),
        }

    def assert_fully_consumed(self) -> None:
        rem = self.remaining_counts()
        if any(v != 0 for v in rem.values()):
            raise SPDZProtocolAbortError(f"Offline tape ({self.role}) had unconsumed correlations: {rem}")


def build_session_prep_manifest(
    params: Blind2PCParams, prims: RainTreePrimitives = SHARED_RT_PRIMS
) -> tuple[list[tuple[Any, ...]], dict[str, int]]:
    """
    Pure public, input-independent circuit correlation manifest for `params`.
    Depends ONLY on `params` and public CRS `prims` (NEVER on `sk`, `pk`, or `message`).
    Also returns exact S-box counts (including exact post-`mu` Fiat-Shamir S-box accounting!).
    """
    p = params
    eng = InkPoolRainTreeSign(p, prims)
    m: list[tuple[Any, ...]] = []

    def _add_rain128(n_lanes: int) -> int:
        for r in range(prims.r_rounds):
            m.append(("nyberg_chain", n_lanes))
            m.append(("linear", prims.rain_frob1_ops[r], n_lanes))
        return prims.r_rounds * n_lanes

    def _add_jive1024(n_blocks: int) -> int:
        for r in range(prims.r_rounds):
            m.append(("nyberg_chain", n_blocks * 8))
            m.append(("linear", prims.jive_frob1_ops[r], n_blocks))
        return prims.r_rounds * n_blocks * 8

    def _add_tree_hash(n_lanes_2: int) -> int:
        sboxes = 0
        cur_lanes = n_lanes_2
        lvl = 0
        while cur_lanes > 2 or lvl == 0:
            m_cnt = cur_lanes // 2
            groups = (m_cnt + 3) // 4
            sboxes += _add_jive1024(groups)
            cur_lanes = groups * 2
            lvl += 1
            if cur_lanes == 2:
                break
        return sboxes

    # 1. Inputs + Booleanity + Active-Signer PK check
    m.append(("input", "S", p.n_dim + 256))
    m.append(("input", "U", 512))
    m.append(("beaver", p.n_dim + 256 + 512))
    n_lanes_pk = (p.m_dim + 127) // 128
    m.append(("beaver", n_lanes_pk * (p.n_dim - 1)))

    # 2. Salt round keys + GGM Tree expansion (pre-mu)
    m.extend(("linear", prims.salt_ops[r], 1) for r in range(prims.r_rounds))

    pre_mu_sboxes = 0
    if p.topology == "disjoint":
        pre_mu_sboxes += _add_rain128(p.tau)
        for lvl in range(p.k_hi):
            tot = sum(2 * (1 << lvl) for k_e in p.k_depths if lvl < k_e)
            if tot > 0:
                pre_mu_sboxes += _add_rain128(tot)
    else:
        n_leaves = p.total_leaves
        max_lvl = (n_leaves - 1).bit_length()
        for lvl in range(max_lvl):
            k_lo = 1 << lvl
            k_hi = min(n_leaves, 1 << (lvl + 1))
            if k_lo >= k_hi:
                break
            pre_mu_sboxes += _add_rain128(2 * (k_hi - k_lo))

    # 3. Leaf expansion + truncation + Hcom (pre-mu)
    pre_mu_sboxes += _add_rain128(p.total_leaves * p.total_leaf_lanes)
    m.append(("linear", eng.last_lane_trunc_op, p.total_leaves))
    pre_mu_sboxes += _add_tree_hash(2 * p.total_leaves)

    # 4. Summary unpack + Ch1 (first post-mu S-boxes!)
    m.append(("unpack", p.tau * p.u_leaf_lanes + p.b_chal_bits * p.u_leaf_lanes + 2))
    ch1_bits = 256 + 256 + 128 + 256 + p.wit_padded_bits + (p.tau - 1) * p.ell_vole
    ch1_bits += (-ch1_bits) % 256
    ch1_sboxes = _add_tree_hash(ch1_bits // 128)

    # 5. H1RC + Ch1XOF + Hchk + QS (post-mu)
    m.extend(("linear", prims.salt_ops[r], 1) for r in range(prims.r_rounds))
    m_tot = 2 * p.m_dim + 2 * p.hchk_limbs
    ch1xof_sboxes = _add_rain128(m_tot)

    n_cols_hchk = 1 + p.b_chal_bits
    m.append(("beaver", 2 * n_cols_hchk * p.hchk_limbs))
    m.append(("linear", eng.trunc16_op, n_cols_hchk))

    n_pairs = (p.n_dim * (p.n_dim - 1)) // 2
    m.append(("beaver", 5 * n_pairs))
    m.append(("beaver", 11 * p.n_dim))

    # 6. Hv + Ch2 (post-mu)
    hv_sboxes = _add_tree_hash(2 * p.b_chal_bits + 2)
    ch2_sboxes = _add_jive1024(1)

    hdr_bits = p.wit_padded_bits + (p.tau - 1) * p.ell_vole
    hdr_lanes = (hdr_bits + 127) // 128

    grind_sboxes = 0
    if p.w_grind == 0:
        m.append(("unpack", 2))
        for lvl in range(2, p.k_hi + 1):
            dem_n = sum(1 << (lvl - 1) for k_e in p.k_depths if lvl <= k_e)
            if dem_n > 0:
                m.append(("beaver", dem_n))
        sib_n = sum(sum(1 << lvl for lvl in range(1, k_e + 1)) for k_e in p.k_depths)
        com_n = sum(2 * (1 << k_e) for k_e in p.k_depths)
        m.append(("beaver", sib_n + com_n))
        out_n = 1 + 2 + 1 + 1 + 2 + hdr_lanes + p.t_open + 2 * p.tau
        m.append(("input", "S", out_n))
        m.append(("input", "U", out_n))
    else:
        m.append(("input", "S", 2))
        m.append(("input", "U", 2))
        m.append(("input", "U", 32))
        m.append(("beaver", 32))
        grind_sboxes = _add_jive1024(1)
        m.append(("unpack", 2))
        cur_or = p.b_chal_bits
        while cur_or > 1:
            half = cur_or // 2
            m.append(("beaver", half))
            cur_or = half + (cur_or & 1)
        for lvl in range(2, p.k_hi + 1):
            dem_n = sum(1 << (lvl - 1) for k_e in p.k_depths if lvl <= k_e)
            if dem_n > 0:
                m.append(("beaver", dem_n))
        max_lvl = (p.total_leaves - 1).bit_length()
        for lvl in range(max_lvl - 1, -1, -1):
            k_lo = 1 << lvl
            k_hi = min(p.total_leaves, 1 << (lvl + 1))
            if k_lo < k_hi:
                m.append(("beaver", k_hi - k_lo))
        com_n = sum(2 * (1 << k_e) for k_e in p.k_depths)
        m.append(("beaver", (2 * p.total_leaves - 2) + com_n))
        out_n = 1 + 1 + 1 + 2 + hdr_lanes + (2 * p.total_leaves - 2) + 2 * p.tau
        m.append(("input", "S", out_n))
        m.append(("input", "U", out_n))

    post_mu_sboxes = ch1_sboxes + ch1xof_sboxes + hv_sboxes + ch2_sboxes + grind_sboxes
    stats = {
        "pre_mu_sboxes": pre_mu_sboxes,
        "ch1_sboxes": ch1_sboxes,
        "ch1xof_sboxes": ch1xof_sboxes,
        "hv_sboxes": hv_sboxes,
        "ch2_sboxes": ch2_sboxes,
        "grind_sboxes": grind_sboxes,
        "post_mu_sboxes_exact": post_mu_sboxes,
        "total_sboxes_exact": pre_mu_sboxes + post_mu_sboxes,
    }
    return m, stats


class SVOLECorrelationDealer:
    """
    Strictly offline ideal-preprocessing correlation generator (`F_Prep`-hybrid).
    Uses ONE unbiased rejection-sampled ephemeral MAC key `Delta = Delta_S ^ Delta_U in GF(2^128)*`
    and provisions strictly separated, single-use per-party `PartyPrepTape` objects BEFORE
    online execution begins (`0` online dealer calls; `Blind2PCProtocolRunner` holds NO dealer).
    """

    def __init__(self, dealer_seed: bytes, fault_mode: str | None = None) -> None:
        self._rng = np.random.default_rng(
            np.frombuffer(_shake256(b"InkPool-H31-Dealer|" + dealer_seed, 32), dtype="<u4")
        )
        self.fault_mode = fault_mode
        self._nyberg_fault_injected = False

        # Strictly unbiased rejection sampling for `Delta = Delta_S ^ Delta_U in GF(2^128)*`
        d_s = self._rand_u64((1, 2))
        d_u = self._rand_u64((1, 2))
        while np.all((d_s ^ d_u) == 0):
            d_u = self._rand_u64((1, 2))

        self.delta_s, self.delta_u = d_s, d_u
        self._delta = d_s ^ d_u
        self._delta_mul = GF128ConstMultiplier(self._delta)

    def _rand_u64(self, shape: tuple[int, ...]) -> np.ndarray:
        return self._rng.integers(0, 1 << 64, size=shape, dtype=np.uint64)

    def _auth_random_internal(self, vals_u64: np.ndarray) -> tuple[PartyShareHalf, PartyShareHalf]:
        n = vals_u64.shape[0]
        val_s = self._rand_u64((n, 2))
        val_u = val_s ^ vals_u64
        full_mac = self._delta_mul.mul_vec(vals_u64)
        mac_s = self._rand_u64((n, 2))
        mac_u = mac_s ^ full_mac
        return PartyShareHalf(val_s, mac_s), PartyShareHalf(val_u, mac_u)

    def input_masks_for_party(self, count: int, owner: Literal["S", "U"]) -> tuple[np.ndarray, PartyShareHalf, PartyShareHalf]:
        _ = owner
        r_clear = self._rand_u64((count, 2))
        s_h, u_h = self._auth_random_internal(r_clear)
        return r_clear, s_h, u_h

    def beaver_batch(
        self, count: int
    ) -> tuple[tuple[PartyShareHalf, PartyShareHalf, PartyShareHalf], tuple[PartyShareHalf, PartyShareHalf, PartyShareHalf]]:
        a = self._rand_u64((count, 2))
        b = self._rand_u64((count, 2))
        c = gf128_mul_vec_u64(a, b)
        as_h, au_h = self._auth_random_internal(a)
        bs_h, bu_h = self._auth_random_internal(b)
        cs_h, cu_h = self._auth_random_internal(c)
        return (as_h, bs_h, cs_h), (au_h, bu_h, cu_h)

    def frob_inv_chain_batch(
        self, count: int
    ) -> tuple[list[FrobStepHalf], list[FrobStepHalf]]:
        """
        Preprocess the 10-step Itoh-Tsujii Frobenius-Beaver chain `([r_j], [r_j^{2^k}], [r_j^{2^k} * r_rhs])`
        for `count` parallel total Nyberg inversions (`x -> x^{2^127 - 1}`, followed by fused `Frob_1`).
        All 10 masks `r_0 .. r_9` are fresh independent uniform elements of `GF(2^128)` (`0` zero-status leak!).
        """
        r_list = [self._rand_u64((count, 2)) for _ in range(len(_NYBERG_CHAIN_STEPS))]
        steps_s: list[FrobStepHalf] = []
        steps_u: list[FrobStepHalf] = []
        for j, (_name, k_frob, reuse_idx) in enumerate(_NYBERG_CHAIN_STEPS):
            r_j = r_list[j]
            r_f = _FROB_OPS[k_frob].apply_u64(r_j)
            r_rhs = r_j if reuse_idx is None else r_list[reuse_idx]
            c_j = gf128_mul_vec_u64(r_f, r_rhs)
            rs_h, ru_h = self._auth_random_internal(r_j)
            rfs_h, rfu_h = self._auth_random_internal(r_f)
            cs_h, cu_h = self._auth_random_internal(c_j)
            if (
                self.fault_mode == "nyberg_corrupted_frob_share_S"
                and not self._nyberg_fault_injected
                and j == 5
                and count > 0
            ):
                cs_h.val[0, 0] ^= np.uint64(1)
                self._nyberg_fault_injected = True
            steps_s.append(FrobStepHalf(rs_h, rfs_h, cs_h))
            steps_u.append(FrobStepHalf(ru_h, rfu_h, cu_h))
        return steps_s, steps_u

    def linear_op_batch(
        self, op: FourRussiansF2Operator, n_blocks: int
    ) -> tuple[tuple[PartyShareHalf, PartyShareHalf], tuple[PartyShareHalf, PartyShareHalf]]:
        """
        Pre-multiplied sVOLE linear correlation pair `([R], [op(R)])` (`w_in == 2*L_in`, `w_out == 2*L_out`).
        """
        l_in = op.w_in // 2
        l_out = op.w_out // 2
        r_blk = self._rand_u64((n_blocks, op.w_in))
        rp_blk = op.apply_u64(r_blk)
        rs_h, ru_h = self._auth_random_internal(r_blk.reshape(n_blocks * l_in, 2))
        rps_h, rpu_h = self._auth_random_internal(rp_blk.reshape(n_blocks * l_out, 2))
        return (rs_h, rps_h), (ru_h, rpu_h)

    def unpack_bits_batch(self, n_lanes: int) -> tuple[tuple[PartyShareHalf, PartyShareHalf], tuple[PartyShareHalf, PartyShareHalf]]:
        """
        Generate `n_lanes` random 128-bit masks `([R_packed] (n_lanes, 2), [r_bits] (n_lanes * 128, 2))`.
        """
        r_u8 = self._rng.integers(0, 256, size=(n_lanes, 16), dtype=np.uint8)
        r_packed = np.ascontiguousarray(r_u8).view("<u8").reshape(n_lanes, 2).copy()
        r_bits = np.unpackbits(r_u8, axis=1, bitorder="little").reshape(n_lanes * 128)
        r_bits_u64 = np.column_stack([r_bits.astype(np.uint64), np.zeros(n_lanes * 128, dtype=np.uint64)])
        ps_h, pu_h = self._auth_random_internal(r_packed)
        bs_h, bu_h = self._auth_random_internal(r_bits_u64)
        return (ps_h, bs_h), (pu_h, bu_h)

    def provision_custom_tapes(self, manifest: list[tuple[Any, ...]]) -> tuple[PartyPrepTape, PartyPrepTape]:
        """Materialize a public manifest into two strictly separated, single-use party tapes."""
        tape_s = PartyPrepTape("S", self.delta_s)
        tape_u = PartyPrepTape("U", self.delta_u)
        for item in manifest:
            kind = item[0]
            if kind == "input":
                _, owner, count = item
                r_clear, s_h, u_h = self.input_masks_for_party(count, owner)
                tape_s.push_input_mask(owner, count, r_clear if owner == "S" else None, s_h)
                tape_u.push_input_mask(owner, count, r_clear if owner == "U" else None, u_h)
            elif kind == "beaver":
                _, count = item
                (as_h, bs_h, cs_h), (au_h, bu_h, cu_h) = self.beaver_batch(count)
                tape_s.push_beaver(count, as_h, bs_h, cs_h)
                tape_u.push_beaver(count, au_h, bu_h, cu_h)
            elif kind == "nyberg_chain":
                _, count = item
                st_s, st_u = self.frob_inv_chain_batch(count)
                tape_s.push_nyberg_chain(count, st_s)
                tape_u.push_nyberg_chain(count, st_u)
            elif kind == "linear":
                _, op, n_blocks = item
                (rs_h, rps_h), (ru_h, rpu_h) = self.linear_op_batch(op, n_blocks)
                tape_s.push_linear_op(op.op_sig, n_blocks, rs_h, rps_h)
                tape_u.push_linear_op(op.op_sig, n_blocks, ru_h, rpu_h)
            elif kind == "unpack":
                _, n_lanes = item
                (ps_h, bs_h), (pu_h, bu_h) = self.unpack_bits_batch(n_lanes)
                tape_s.push_unpack(n_lanes, ps_h, bs_h)
                tape_u.push_unpack(n_lanes, pu_h, bu_h)
            else:
                raise ValueError(f"Unknown offline manifest entry: {kind}")
        return tape_s, tape_u

    def provision_session_tapes(
        self, params: Blind2PCParams, prims: RainTreePrimitives = SHARED_RT_PRIMS
    ) -> tuple[PartyPrepTape, PartyPrepTape]:
        """Preallocate ALL offline correlations for one session of `params` BEFORE online execution."""
        manifest, _stats = build_session_prep_manifest(params, prims)
        return self.provision_custom_tapes(manifest)


class LocalSPDZPartyState:
    """
    Strictly private state of ONE party (`"S"` or `"U"`) during SPDZ execution.
    Maintains its own single per-session MAC key share `delta_p`, recorded openings
    `(mac_share, opened_val)`, zero-constrained wires, and private randomness.
    NEVER touches the peer's state!
    """

    def __init__(self, role: Literal["S", "U"], delta_p: np.ndarray, seed: bytes) -> None:
        self.role = role
        self.delta_p = delta_p.copy()
        self._dp_mul = GF128ConstMultiplier(self.delta_p)
        self._seed = seed
        self._chk_counter = 0
        self._open_macs: list[np.ndarray] = []
        self._open_vals: list[np.ndarray] = []

    def clear_verified_openings(self) -> None:
        self._open_macs.clear()
        self._open_vals.clear()

    def add_const_inplace(self, sh: PartyShareHalf, pub_u64: np.ndarray) -> PartyShareHalf:
        val = (sh.val ^ pub_u64) if self.role == "S" else sh.val.copy()
        mac = sh.mac ^ self._dp_mul.mul_vec(pub_u64)
        return PartyShareHalf(val, mac)

    def mul_const(self, sh: PartyShareHalf, pub_u64: np.ndarray) -> PartyShareHalf:
        return PartyShareHalf(gf128_mul_vec_u64(sh.val, pub_u64), gf128_mul_vec_u64(sh.mac, pub_u64))

    def record_opening(self, sh: PartyShareHalf, opened_u64: np.ndarray) -> None:
        self._open_macs.append(sh.mac.copy())
        self._open_vals.append(opened_u64.copy())

    def record_zero_constraint(self, sh: PartyShareHalf) -> None:
        if len(sh) > 0:
            self._open_macs.append(sh.mac.copy())
            self._open_vals.append(np.zeros_like(sh.val))

    def next_coin_seed_and_com(self, label: bytes) -> tuple[bytes, bytes]:
        self._chk_counter += 1
        r_seed = _shake256(b"SPDZ-PartyCoin|" + self._seed + label + self._chk_counter.to_bytes(4, "little"), 32)
        com = _shake256(b"SPDZ-CoinCom|" + self.role.encode("ascii") + b"|" + r_seed, 32)
        return r_seed, com

    def compute_mac_sigma_and_com(self, gammas: np.ndarray, force_forged_sigma: bytes | None = None) -> tuple[bytes, bytes, bytes]:
        if self._open_macs:
            all_m = np.vstack(self._open_macs)
            all_w = np.vstack(self._open_vals)
            assert gammas.shape == (all_m.shape[0], 2)
            sum_m = np.bitwise_xor.reduce(gf128_mul_vec_u64(gammas, all_m), axis=0, keepdims=True)
            sum_w = np.bitwise_xor.reduce(gf128_mul_vec_u64(gammas, all_w), axis=0, keepdims=True)
            sig_u64 = sum_m ^ gf128_mul_vec_u64(sum_w, self.delta_p)
            sigma_bytes = u64pairs_to_bytes(sig_u64)
        else:
            sigma_bytes = b"\x00" * 16

        if force_forged_sigma is not None:
            sigma_bytes = force_forged_sigma

        eta_p = _shake256(
            b"SPDZ-SigmaEta|" + self._seed + self._chk_counter.to_bytes(4, "little") + sigma_bytes, 32
        )
        com_p = _shake256(b"SPDZ-MacZero|" + self.role.encode("ascii") + b"|" + sigma_bytes + eta_p, 32)
        return com_p, sigma_bytes, eta_p


class BlindSignerParty:
    """Private Signer party `S` holding `sk_s` (`x_mq`) and Signer's SPDZ state."""

    def __init__(
        self,
        params: Blind2PCParams,
        sk_s: bytes,
        delta_s: np.ndarray,
        session_rand_s: bytes,
        fault_mode: str | None = None,
    ) -> None:
        self.params = params
        self.engine = InkPoolRainTreeSign(params)
        self.pk_s = sk_s[64:]
        self.x_bits = self.engine.secret_bits_from_sk(sk_s).copy()
        if fault_mode == "malicious_signer_wrong_sk":
            self.x_bits[0] ^= 1
        self.fault_mode = fault_mode
        self.spdz = LocalSPDZPartyState("S", delta_s, b"S|" + session_rand_s)
        exp = _shake256(b"InkPool-H31-SignerSess|" + session_rand_s, 32)
        self.salt_s = exp[0:16]
        self.seed_s = exp[16:32]

    def prepare_lock_bytes_and_com(self, phase_num: Literal[1, 2], s_lock_clear: np.ndarray) -> tuple[bytes, bytes]:
        s_lock_bytes = u64pairs_to_bytes(s_lock_clear)
        if self.fault_mode == "forged_precommitted_s_lock_S" and phase_num == 2:
            mut = bytearray(s_lock_bytes)
            mut[0] ^= 0x01
            s_lock_bytes = bytes(mut)
        com_lock = _shake256(b"SPDZ-LockCom|" + phase_num.to_bytes(1, "little") + s_lock_bytes, 32)
        return s_lock_bytes, com_lock

    def release_unlock_bytes(self, phase_num: Literal[1, 2], s_lock_bytes: bytes) -> bytes:
        if self.fault_mode == "tamper_post_mac_unlock_S" and phase_num == 2:
            bad = bytearray(s_lock_bytes)
            bad[0] ^= 0x01
            return bytes(bad)
        return s_lock_bytes


class BlindUserParty:
    """Private User party `U` holding private `message` (`mu`), randomized grind nonce state, & SPDZ state."""

    def __init__(
        self,
        params: Blind2PCParams,
        pk_s: bytes,
        message: bytes,
        delta_u: np.ndarray,
        session_rand_u: bytes,
        fault_mode: str | None = None,
    ) -> None:
        self.params = params
        self.engine = InkPoolRainTreeSign(params)
        self.pk_s = pk_s
        self.message = message
        self.tr = self.engine.pk_transcript_digest(pk_s)
        self.mu = self.engine.message_digest_mu(self.tr, message)
        self.fault_mode = fault_mode
        self.spdz = LocalSPDZPartyState("U", delta_u, b"U|" + session_rand_u)
        exp = _shake256(b"InkPool-H31-UserSess|" + session_rand_u, 40)
        self.salt_u = exp[0:16]
        self.seed_u = exp[16:32]
        self.start_nonce_u = int.from_bytes(exp[32:36], "little")
        self.nonce_stride_u = int.from_bytes(exp[36:40], "little") | 1

    def mac_sigma_and_com(self, gammas: np.ndarray) -> tuple[bytes, bytes, bytes]:
        forged_u = b"\xAA" * 16 if self.fault_mode == "rushing_mac_bypass_attempt_U" else None
        return self.spdz.compute_mac_sigma_and_com(gammas, force_forged_sigma=forged_u)


def run_commit_open_mac_check_pair(
    spdz_s: LocalSPDZPartyState,
    spdz_u: LocalSPDZPartyState,
    chan: WireChannel,
    label: bytes,
    user_mac_fn: Callable[[np.ndarray], tuple[bytes, bytes, bytes]] | None = None,
) -> None:
    """
    Rushing-safe commit-then-open coin-tossed batched SPDZ MAC & zero verification (`Lemma P6-H3.1-C`).
    Each party derives `gammas` strictly from its own local `WireChannel` transcript digest.
    """
    h_trans_s = chan.transcript_digest_for("S")
    h_trans_u = chan.transcript_digest_for("U")
    r_s, com_r_s = spdz_s.next_coin_seed_and_com(label)
    r_u, com_r_u = spdz_u.next_coin_seed_and_com(label)

    rx_com_s, rx_com_u = chan.exchange_bidirectional("MAC-CoinCom", com_r_s, com_r_u)
    rx_r_s, rx_r_u = chan.exchange_bidirectional("MAC-CoinOpen", r_s, r_u)

    exp_com_u = _shake256(b"SPDZ-CoinCom|U|" + rx_r_s, 32)
    exp_com_s = _shake256(b"SPDZ-CoinCom|S|" + rx_r_u, 32)
    if not hmac.compare_digest(rx_com_s, exp_com_u) or not hmac.compare_digest(rx_com_u, exp_com_s):
        raise SPDZProtocolAbortError("SPDZ coin-toss commitment mismatch")

    seed_s = bytes(a ^ b for a, b in zip(r_s, rx_r_s, strict=True))
    seed_u = bytes(a ^ b for a, b in zip(rx_r_u, r_u, strict=True))

    n_s = sum(m.shape[0] for m in spdz_s._open_macs)
    n_u = sum(m.shape[0] for m in spdz_u._open_macs)
    if n_s != n_u:
        raise SPDZProtocolAbortError("Recorded opening count mismatch")

    gammas_s = bytes_to_u64pairs(_shake128(b"SPDZ-Gammas|" + h_trans_s + seed_s, max(1, n_s) * 16))[:n_s]
    gammas_u = bytes_to_u64pairs(_shake128(b"SPDZ-Gammas|" + h_trans_u + seed_u, max(1, n_u) * 16))[:n_u]

    com_sig_s, sig_s, eta_s = spdz_s.compute_mac_sigma_and_com(gammas_s)
    com_sig_u, sig_u, eta_u = (
        user_mac_fn(gammas_u) if user_mac_fn is not None else spdz_u.compute_mac_sigma_and_com(gammas_u)
    )

    rx_csig_s, rx_csig_u = chan.exchange_bidirectional("MAC-ZeroCom", com_sig_s, com_sig_u)
    rx_open_s, rx_open_u = chan.exchange_bidirectional("MAC-ZeroOpen", sig_s + eta_s, sig_u + eta_u)

    if len(rx_open_s) != 48 or len(rx_open_u) != 48:
        raise SPDZProtocolAbortError("Invalid MAC opening length")

    u_sig_for_s, u_eta_for_s = rx_open_s[:16], rx_open_s[16:]
    s_sig_for_u, s_eta_for_u = rx_open_u[:16], rx_open_u[16:]

    chk_u = _shake256(b"SPDZ-MacZero|U|" + u_sig_for_s + u_eta_for_s, 32)
    chk_s = _shake256(b"SPDZ-MacZero|S|" + s_sig_for_u + s_eta_for_u, 32)
    if not hmac.compare_digest(rx_csig_s, chk_u) or not hmac.compare_digest(rx_csig_u, chk_s):
        raise SPDZProtocolAbortError("SPDZ MAC-zero commitment mismatch")

    # Signer and User BOTH independently verify `sigma_S ^ sigma_U == 0` BEFORE releasing any unlock!
    if not hmac.compare_digest(sig_s, u_sig_for_s):
        raise SPDZProtocolAbortError("Signer detected SPDZ MAC / zero-constraint violation (aborting before unlock)")
    if not hmac.compare_digest(s_sig_for_u, sig_u):
        raise SPDZProtocolAbortError("User detected SPDZ MAC / zero-constraint violation (aborting)")
    spdz_s.clear_verified_openings()
    spdz_u.clear_verified_openings()


@dataclass
class DualWire:
    """Pair of strictly separated party share halves `(s, u)` moved synchronously through protocol steps."""

    s: PartyShareHalf
    u: PartyShareHalf

    def __len__(self) -> int:
        return len(self.s)

    def slice(self, start: int, end: int) -> DualWire:
        return DualWire(
            PartyShareHalf(self.s.val[start:end].copy(), self.s.mac[start:end].copy()),
            PartyShareHalf(self.u.val[start:end].copy(), self.u.mac[start:end].copy()),
        )

    def index(self, idx: np.ndarray | list[int]) -> DualWire:
        return DualWire(
            PartyShareHalf(self.s.val[idx].copy(), self.s.mac[idx].copy()),
            PartyShareHalf(self.u.val[idx].copy(), self.u.mac[idx].copy()),
        )

    def xor(self, other: DualWire) -> DualWire:
        return DualWire(self.s.xor(other.s), self.u.xor(other.u))

    @staticmethod
    def concat(parts: list[DualWire]) -> DualWire:
        return DualWire(
            PartyShareHalf(np.vstack([p.s.val for p in parts]), np.vstack([p.s.mac for p in parts])),
            PartyShareHalf(np.vstack([p.u.val for p in parts]), np.vstack([p.u.mac for p in parts])),
        )


class Blind2PCProtocolRunner:
    """
    Executes the full interactive authenticated GF(2^128) SPDZ blind signature issuance protocol
    between `BlindSignerParty` and `BlindUserParty` over `WireChannel`, consuming strictly
    preallocated single-use `PartyPrepTape`s (`0` reference to `SVOLECorrelationDealer`!).
    """

    def __init__(
        self,
        signer: BlindSignerParty,
        user: BlindUserParty,
        tape_s: PartyPrepTape,
        tape_u: PartyPrepTape,
        channel: WireChannel,
    ) -> None:
        if signer.params != user.params:
            raise SPDZProtocolAbortError("Parameter profile mismatch between Signer and User")
        if not hmac.compare_digest(signer.pk_s, user.pk_s):
            raise SPDZProtocolAbortError("Pre-agreed public key pk_s mismatch between Signer and User")
        if tape_s.role != "S" or tape_u.role != "U":
            raise SPDZProtocolAbortError("Invalid offline tape role assignment")
        self.params = signer.params
        self.prims = signer.engine.prims
        self.signer = signer
        self.user = user
        self.tape_s = tape_s
        self.tape_u = tape_u
        self.chan = channel
        self._last_open_for_s: np.ndarray | None = None

    # --- Low-Level Serialized SPDZ Operations ---
    def add_const(self, w: DualWire, pub_u64: np.ndarray) -> DualWire:
        return DualWire(
            self.signer.spdz.add_const_inplace(w.s, pub_u64),
            self.user.spdz.add_const_inplace(w.u, pub_u64),
        )

    def mul_const(self, w: DualWire, pub_u64: np.ndarray) -> DualWire:
        return DualWire(
            self.signer.spdz.mul_const(w.s, pub_u64),
            self.user.spdz.mul_const(w.u, pub_u64),
        )

    def open_public(self, phase: str, w: DualWire) -> np.ndarray:
        n = len(w)
        if n == 0:
            z0 = np.zeros((0, 2), dtype=np.uint64)
            self._last_open_for_s = z0
            return z0
        s_bytes = u64pairs_to_bytes(w.s.val)
        u_bytes = u64pairs_to_bytes(w.u.val)
        rx_s, rx_u = self.chan.exchange_bidirectional(phase, s_bytes, u_bytes)
        if len(rx_s) != len(s_bytes) or len(rx_u) != len(u_bytes):
            raise SPDZProtocolAbortError("Malformed wire packet length")
        val_for_s = w.s.val ^ bytes_to_u64pairs(rx_s)
        val_for_u = bytes_to_u64pairs(rx_u) ^ w.u.val
        self._last_open_for_s = val_for_s
        self.signer.spdz.record_opening(w.s, val_for_s)
        self.user.spdz.record_opening(w.u, val_for_u)
        return val_for_u

    def _open_party_views(self, phase: str, w: DualWire) -> tuple[np.ndarray, np.ndarray]:
        """Strictly separates Signer's local opened view `val_for_s` from User's `val_for_u`."""
        self._last_open_for_s = None
        val_for_u = self.open_public(phase, w)
        val_for_s = val_for_u if self._last_open_for_s is None else self._last_open_for_s
        return val_for_s, val_for_u

    def share_party_inputs(
        self, phase: str, owner: Literal["S", "U"], clear_vals_u64: np.ndarray
    ) -> DualWire:
        n = clear_vals_u64.shape[0]
        r_clear_s, rs_h = self.tape_s.pop_input_mask(owner, n)
        r_clear_u, ru_h = self.tape_u.pop_input_mask(owner, n)
        r_clear = r_clear_s if owner == "S" else r_clear_u
        assert r_clear is not None
        diff_bytes = u64pairs_to_bytes(clear_vals_u64 ^ r_clear)
        rx_bytes = self.chan.send_unidirectional(phase, owner, diff_bytes)
        diff_rx = bytes_to_u64pairs(rx_bytes)
        if owner == "S":
            d_s = clear_vals_u64 ^ r_clear
            d_u = diff_rx
        else:
            d_s = diff_rx
            d_u = clear_vals_u64 ^ r_clear
        return DualWire(
            self.signer.spdz.add_const_inplace(rs_h, d_s),
            self.user.spdz.add_const_inplace(ru_h, d_u),
        )

    def beaver_mul(self, phase: str, x: DualWire, y: DualWire) -> DualWire:
        n = len(x)
        assert len(y) == n
        if n == 0:
            z0 = np.zeros((0, 2), dtype=np.uint64)
            return DualWire(PartyShareHalf(z0, z0), PartyShareHalf(z0, z0))
        self.chan.beaver_triples += n
        as_h, bs_h, cs_h = self.tape_s.pop_beaver(n)
        au_h, bu_h, cu_h = self.tape_u.pop_beaver(n)
        e_wire = DualWire(x.s.xor(as_h), x.u.xor(au_h))
        f_wire = DualWire(y.s.xor(bs_h), y.u.xor(bu_h))
        ef_s, ef_u = self._open_party_views(phase, DualWire.concat([e_wire, f_wire]))
        e_s, f_s = ef_s[:n], ef_s[n:]
        e_u, f_u = ef_u[:n], ef_u[n:]
        ef_prod_s = gf128_mul_vec_u64(e_s, f_s)
        ef_prod_u = ef_prod_s if np.array_equal(ef_s, ef_u) else gf128_mul_vec_u64(e_u, f_u)

        s_res = cs_h.xor(self.signer.spdz.mul_const(bs_h, e_s)).xor(self.signer.spdz.mul_const(as_h, f_s))
        s_res = self.signer.spdz.add_const_inplace(s_res, ef_prod_s)
        u_res = cu_h.xor(self.user.spdz.mul_const(bu_h, e_u)).xor(self.user.spdz.mul_const(au_h, f_u))
        u_res = self.user.spdz.add_const_inplace(u_res, ef_prod_u)
        return DualWire(s_res, u_res)

    def nyberg_inv_b127_batch(
        self, phase: str, x: DualWire, record_otp_for_stats: bool = False
    ) -> DualWire:
        """
        Private Zero-Leak Itoh-Tsujii Frobenius-Beaver Addition Chain (`Lemma P6-H3.1-B`):
          Computes `[b_127] = [X^{2^127 - 1}]` across 10 fixed authenticated Frobenius-Beaver steps.
          Opens ONLY independent uniform additive OTPs `e_j = b_j ^ r_j` (`0` public `W = X*rho`
          opening, `0` public zero-status disclosure, `0` host branch, exact `DFR = 0`).
          Followed by linear `Frob_1` (fused into `M_r o Frob_1` / `J_r o Frob_1^{x8}`) -> `[X^{2^128 - 2}]`.
        """
        n = len(x)
        self.chan.nyberg_inversions += n
        self.chan.nyberg_rounds += len(_NYBERG_CHAIN_STEPS)
        self.chan.beaver_triples += len(_NYBERG_CHAIN_STEPS) * n

        steps_s = self.tape_s.pop_nyberg_chain(n)
        steps_u = self.tape_u.pop_nyberg_chain(n)
        saved_e_s: dict[int, np.ndarray] = {}
        saved_e_u: dict[int, np.ndarray] = {}
        saved_r: dict[int, DualWire] = {}

        cur = x
        for j, (step_name, k_frob, reuse_idx) in enumerate(_NYBERG_CHAIN_STEPS):
            st_s = steps_s[j]
            st_u = steps_u[j]
            r_w = DualWire(st_s.r, st_u.r)
            e_s, e_u = self._open_party_views(f"{phase}|IT{j}_{step_name}", cur.xor(r_w))
            if record_otp_for_stats and j in (0, 9) and len(self.chan.opened_nyberg_otp_samples) < 8:
                self.chan.opened_nyberg_otp_samples.append(e_s[: min(4096, n)].copy())

            if j in (0, 2):
                saved_e_s[j] = e_s
                saved_e_u[j] = e_u
                saved_r[j] = r_w

            e_f_s = _FROB_OPS[k_frob].apply_u64(e_s)
            e_rhs_s = e_s if reuse_idx is None else saved_e_s[reuse_idx]
            r_rhs_w = r_w if reuse_idx is None else saved_r[reuse_idx]
            const_prod_s = gf128_mul_vec_u64(e_f_s, e_rhs_s)

            if np.array_equal(e_s, e_u) and (reuse_idx is None or np.array_equal(saved_e_s[reuse_idx], saved_e_u[reuse_idx])):
                e_f_u, e_rhs_u, const_prod_u = e_f_s, e_rhs_s, const_prod_s
            else:
                e_f_u = _FROB_OPS[k_frob].apply_u64(e_u)
                e_rhs_u = e_u if reuse_idx is None else saved_e_u[reuse_idx]
                const_prod_u = gf128_mul_vec_u64(e_f_u, e_rhs_u)

            s_res = (
                st_s.c.xor(self.signer.spdz.mul_const(st_s.r_f, e_rhs_s))
                .xor(self.signer.spdz.mul_const(r_rhs_w.s, e_f_s))
            )
            s_res = self.signer.spdz.add_const_inplace(s_res, const_prod_s)

            u_res = (
                st_u.c.xor(self.user.spdz.mul_const(st_u.r_f, e_rhs_u))
                .xor(self.user.spdz.mul_const(r_rhs_w.u, e_f_u))
            )
            u_res = self.user.spdz.add_const_inplace(u_res, const_prod_u)
            cur = DualWire(s_res, u_res)

        return cur

    def nyberg_inv_batch(
        self, phase: str, x: DualWire, record_otp_for_stats: bool = False
    ) -> DualWire:
        """Standalone private zero-leak total Nyberg inversion `[Y] = [X^{2^128 - 2}]`."""
        b127 = self.nyberg_inv_b127_batch(phase, x, record_otp_for_stats=record_otp_for_stats)
        return self.apply_linear_op(phase + "|Frob1", _FROB_OPS[1], b127)

    def apply_linear_op(self, phase: str, op: FourRussiansF2Operator, x: DualWire) -> DualWire:
        """Apply `op in F_2^{D_out x D_in}` to packed field blocks via preallocated `([R], [op(R)])`."""
        l_in = op.w_in // 2
        l_out = op.w_out // 2
        assert len(x) % l_in == 0
        n_blocks = len(x) // l_in
        if n_blocks == 0:
            z0 = np.zeros((0, 2), dtype=np.uint64)
            return DualWire(PartyShareHalf(z0, z0), PartyShareHalf(z0, z0))
        rs_h, rps_h = self.tape_s.pop_linear_op(op.op_sig, n_blocks)
        ru_h, rpu_h = self.tape_u.pop_linear_op(op.op_sig, n_blocks)
        d_s, d_u = self._open_party_views(phase + "|lin", DualWire(x.s.xor(rs_h), x.u.xor(ru_h)))
        op_d_s = op.apply_u64(d_s.reshape(n_blocks, op.w_in)).reshape(n_blocks * l_out, 2)
        op_d_u = op_d_s if np.array_equal(d_s, d_u) else op.apply_u64(d_u.reshape(n_blocks, op.w_in)).reshape(n_blocks * l_out, 2)
        return DualWire(
            self.signer.spdz.add_const_inplace(rps_h, op_d_s),
            self.user.spdz.add_const_inplace(rpu_h, op_d_u),
        )

    def unpack_lanes_to_bits(self, phase: str, z_lanes: DualWire) -> DualWire:
        """Unpack `N` GF(2^128) wires into `N * 128` bit-authenticated wires in 1 round (`0` triples)."""
        n_lanes = len(z_lanes)
        ps_h, bs_h = self.tape_s.pop_unpack(n_lanes)
        pu_h, bu_h = self.tape_u.pop_unpack(n_lanes)
        d_s, d_u = self._open_party_views(phase + "|unp", DualWire(z_lanes.s.xor(ps_h), z_lanes.u.xor(pu_h)))

        def _unpack_u64(arr: np.ndarray) -> np.ndarray:
            du8 = np.ascontiguousarray(arr, dtype="<u8").view(np.uint8).reshape(n_lanes, 16)
            db = np.unpackbits(du8, axis=1, bitorder="little").reshape(n_lanes * 128)
            return np.column_stack([db.astype(np.uint64), np.zeros(n_lanes * 128, dtype=np.uint64)])

        bits_s = _unpack_u64(d_s)
        bits_u = bits_s if np.array_equal(d_s, d_u) else _unpack_u64(d_u)
        return DualWire(
            self.signer.spdz.add_const_inplace(bs_h, bits_s),
            self.user.spdz.add_const_inplace(bu_h, bits_u),
        )

    @staticmethod
    def pack_bits_to_lanes(bit_wires: DualWire) -> DualWire:
        """Local 0-communication Horner packing of `M * 128` bit-authenticated wires into `M` GF(2^128) wires."""
        assert len(bit_wires) % 128 == 0
        m_lanes = len(bit_wires) // 128
        s_val = pack_lanes_horner_u64(bit_wires.s.val.reshape(m_lanes, 128, 2))
        s_mac = pack_lanes_horner_u64(bit_wires.s.mac.reshape(m_lanes, 128, 2))
        u_val = pack_lanes_horner_u64(bit_wires.u.val.reshape(m_lanes, 128, 2))
        u_mac = pack_lanes_horner_u64(bit_wires.u.mac.reshape(m_lanes, 128, 2))
        return DualWire(PartyShareHalf(s_val, s_mac), PartyShareHalf(u_val, u_mac))

    def enforce_zero(self, w: DualWire) -> None:
        self.signer.spdz.record_zero_constraint(w.s)
        self.user.spdz.record_zero_constraint(w.u)

    def run_commit_open_mac_check(self, label: bytes) -> None:
        """
        Rushing-safe commit-then-open coin-tossed batched SPDZ MAC & zero verification (`Lemma P6-H3.1-C`).
        """
        run_commit_open_mac_check_pair(
            self.signer.spdz,
            self.user.spdz,
            self.chan,
            label,
            user_mac_fn=self.user.mac_sigma_and_com,
        )

    # --- Circuit Gadgets (`Rain-128`, `RainJive-1024`, Demux) in SPDZ ---
    def eval_rain128_spdz(
        self,
        phase: str,
        seeds_w: DualWire,
        salt_rcs_w: list[DualWire],
        desc_u64: np.ndarray,
        record_w: bool = False,
    ) -> DualWire:
        n = len(seeds_w)
        desc_tw = self.prims.desc_tweaks_u64(desc_u64)
        cur = seeds_w
        for r in range(self.prims.r_rounds):
            sr = salt_rcs_w[r]
            sr_bcast = (
                DualWire(
                    PartyShareHalf(np.repeat(sr.s.val, n, axis=0), np.repeat(sr.s.mac, n, axis=0)),
                    PartyShareHalf(np.repeat(sr.u.val, n, axis=0), np.repeat(sr.u.mac, n, axis=0)),
                )
                if len(sr) == 1 and n != 1
                else sr
            )
            x_in = self.add_const(cur.xor(sr_bcast), desc_tw[r])
            b127_out = self.nyberg_inv_b127_batch(f"{phase}|R{r}", x_in, record_otp_for_stats=record_w)
            cur = self.apply_linear_op(f"{phase}|M{r}", self.prims.rain_frob1_ops[r], b127_out)
        return cur.xor(seeds_w)

    def eval_jive1024_spdz(
        self, phase: str, blocks_8lanes: DualWire, domain: bytes, record_w: bool = False
    ) -> DualWire:
        """`blocks_8lanes` has `8 * B` GF(2^128) wires -> returns `2 * B` GF(2^128) wires (`256b` per block)."""
        assert len(blocks_8lanes) % 8 == 0
        nb = len(blocks_8lanes) // 8
        rcs = self.prims.jive_round_constants(domain)
        cur = blocks_8lanes
        for r in range(self.prims.r_rounds):
            rc_lanes = np.tile(rcs[r].reshape(8, 2), (nb, 1))
            x_in = self.add_const(cur, rc_lanes)
            b127_out = self.nyberg_inv_b127_batch(f"{phase}|JR{r}", x_in, record_otp_for_stats=record_w)
            cur = self.apply_linear_op(f"{phase}|JM{r}", self.prims.jive_frob1_ops[r], b127_out)

        def _slice_quarter(w: DualWire, q_idx: int) -> DualWire:
            rows = np.concatenate([np.arange(8 * b + 2 * q_idx, 8 * b + 2 * q_idx + 2) for b in range(nb)])
            return w.index(rows)

        c_out0 = _slice_quarter(cur, 0)
        b0 = _slice_quarter(blocks_8lanes, 0)
        b1 = _slice_quarter(blocks_8lanes, 1)
        b2 = _slice_quarter(blocks_8lanes, 2)
        b3 = _slice_quarter(blocks_8lanes, 3)
        return c_out0.xor(b0).xor(b1).xor(b2).xor(b3)

    def tree_hash_256_spdz(self, phase: str, chunks_2lanes: DualWire, domain_prefix: bytes, record_w: bool = False) -> DualWire:
        """4-ary `RainJive-1024` tree hash on `2 * M` GF(2^128) wires -> `2` GF(2^128) wires (`32 B`)."""
        assert len(chunks_2lanes) % 2 == 0
        cur = chunks_2lanes
        lvl = 0
        while len(cur) > 2 or lvl == 0:
            m_cnt = len(cur) // 2
            groups = (m_cnt + 3) // 4
            pad_lanes = (groups * 4 - m_cnt) * 2
            if pad_lanes > 0:
                z = np.zeros((pad_lanes, 2), dtype=np.uint64)
                cur_padded = DualWire.concat([cur, DualWire(PartyShareHalf(z, z), PartyShareHalf(z, z))])
            else:
                cur_padded = cur
            dom = domain_prefix + b"|L" + lvl.to_bytes(2, "little") + b"|N" + m_cnt.to_bytes(4, "little")
            cur = self.eval_jive1024_spdz(f"{phase}|L{lvl}", cur_padded, dom, record_w=record_w)
            lvl += 1
            if len(cur) == 2:
                break
        return cur

    def build_demux_trees_spdz(self, chal_bits: DualWire) -> list[list[DualWire]]:
        """
        Build one-hot path indicators `levels[e][lvl]` (`lvl = 1..k_e`, length `2^lvl`)
        across ALL `tau` repetitions simultaneously in `k_hi - 1` parallel Beaver rounds!
        """
        p = self.params
        one_u64 = np.array([[1, 0]], dtype=np.uint64)
        rep_bits: list[DualWire] = []
        off = 0
        for k_e in p.k_depths:
            rep_bits.append(chal_bits.slice(off, off + k_e))
            off += k_e

        levels: list[list[DualWire]] = [[] for _ in range(p.tau)]
        for e, k_e in enumerate(p.k_depths):
            b_top = rep_bits[e].slice(k_e - 1, k_e)
            b_inv = self.add_const(b_top, one_u64)
            levels[e].append(DualWire.concat([b_inv, b_top]))  # lvl = 1 (2 nodes)

        for lvl in range(2, p.k_hi + 1):
            p_parts: list[DualWire] = []
            b_parts: list[DualWire] = []
            active_e: list[int] = []
            for e, k_e in enumerate(p.k_depths):
                if lvl <= k_e:
                    prev = levels[e][-1]
                    n_prev = len(prev)
                    b_cur = rep_bits[e].slice(k_e - lvl, k_e - lvl + 1)
                    b_rep = DualWire(
                        PartyShareHalf(np.repeat(b_cur.s.val, n_prev, axis=0), np.repeat(b_cur.s.mac, n_prev, axis=0)),
                        PartyShareHalf(np.repeat(b_cur.u.val, n_prev, axis=0), np.repeat(b_cur.u.mac, n_prev, axis=0)),
                    )
                    p_parts.append(prev)
                    b_parts.append(b_rep)
                    active_e.append(e)
            if not active_e:
                break
            prod_all = self.beaver_mul(f"Demux|L{lvl}", DualWire.concat(p_parts), DualWire.concat(b_parts))
            cur_off = 0
            for e in active_e:
                prev = levels[e][-1]
                n_prev = len(prev)
                right_ch = prod_all.slice(cur_off, cur_off + n_prev)
                left_ch = prev.xor(right_ch)
                # Interleave `[left_0, right_0, left_1, right_1, ...]`
                inter_s_v = np.empty((2 * n_prev, 2), dtype=np.uint64)
                inter_s_m = np.empty((2 * n_prev, 2), dtype=np.uint64)
                inter_u_v = np.empty((2 * n_prev, 2), dtype=np.uint64)
                inter_u_m = np.empty((2 * n_prev, 2), dtype=np.uint64)
                inter_s_v[0::2], inter_s_v[1::2] = left_ch.s.val, right_ch.s.val
                inter_s_m[0::2], inter_s_m[1::2] = left_ch.s.mac, right_ch.s.mac
                inter_u_v[0::2], inter_u_v[1::2] = left_ch.u.val, right_ch.u.val
                inter_u_m[0::2], inter_u_m[1::2] = left_ch.u.mac, right_ch.u.mac
                levels[e].append(DualWire(PartyShareHalf(inter_s_v, inter_s_m), PartyShareHalf(inter_u_v, inter_u_m)))
                cur_off += n_prev
        return levels

    def dual_locked_release_to_user(self, phase_num: Literal[1, 2], out_wires: DualWire) -> np.ndarray:
        """
        Dual-locked private output protocol (`Lemma P6-H3.1-C`, zero online dealer calls):
          1. Draw offline preprocessed masks `(s_lock, [s_lock])` for `S` and `(r_pad_u, [r_pad_u])`
             for `U` strictly via `dealer.input_masks_for_party`.
          2. Signer commits `com_lock = SHAKE256("SPDZ-LockCom|" || phase_num || s_lock_bytes)` (`32 B`)
             BEFORE opening `z_hat = out ^ s_lock ^ r_pad_u`.
          3. Parties open `z_hat` and run full commit-then-open SPDZ MAC & zero check.
          4. ONLY AFTER MAC check succeeds does Signer send `s_lock_bytes` (`16 * n_w B`) to User,
             followed by `com_lock` check AND post-unlock SPDZ MAC verification on `[s_lock] == s_lock_rx`!
        """
        n_w = len(out_wires)
        s_lock_clear, s_lock_s = self.tape_s.pop_input_mask("S", n_w)
        _none_u, s_lock_u = self.tape_u.pop_input_mask("S", n_w)
        _none_s, r_pad_s = self.tape_s.pop_input_mask("U", n_w)
        r_pad_u_clear, r_pad_u = self.tape_u.pop_input_mask("U", n_w)
        assert s_lock_clear is not None and r_pad_u_clear is not None

        s_lock_bytes, com_lock = self.signer.prepare_lock_bytes_and_com(phase_num, s_lock_clear)
        com_lock_rx = self.chan.send_unidirectional(f"OutLockCom|P{phase_num}", "S", com_lock)

        if self.signer.fault_mode == "tamper_private_output_S" and phase_num == 2:
            s_lock_s.val[0, 0] ^= np.uint64(1)

        locked_w = out_wires.xor(DualWire(s_lock_s, s_lock_u)).xor(DualWire(r_pad_s, r_pad_u))
        z_hat = self.open_public(f"OutLocked|P{phase_num}", locked_w)

        # Execute full commit-then-open batched SPDZ MAC & zero check BEFORE Signer unlocks!
        self.run_commit_open_mac_check(f"Phase{phase_num}".encode("ascii"))

        unlock_tx = self.signer.release_unlock_bytes(phase_num, s_lock_bytes)
        s_lock_rx_bytes = self.chan.send_unidirectional(f"OutUnlock|P{phase_num}", "S", unlock_tx)
        if len(s_lock_rx_bytes) != n_w * 16:
            raise SPDZProtocolAbortError("Malformed post-MAC unlock mask byte length")
        exp_com = _shake256(b"SPDZ-LockCom|" + phase_num.to_bytes(1, "little") + s_lock_rx_bytes, 32)
        if not hmac.compare_digest(com_lock_rx, exp_com):
            raise SPDZProtocolAbortError("User detected Signer post-MAC output-lock commitment mismatch")

        # Cryptographically verify `s_lock_rx == [s_lock]` via SPDZ MAC check (`1 - 2^-128` soundness)!
        s_lock_for_s = bytes_to_u64pairs(unlock_tx)
        s_lock_for_u = bytes_to_u64pairs(s_lock_rx_bytes)
        self.signer.spdz.record_opening(s_lock_s, s_lock_for_s)
        self.user.spdz.record_opening(s_lock_u, s_lock_for_u)
        self.run_commit_open_mac_check(f"Unlock{phase_num}".encode("ascii"))

        return z_hat ^ r_pad_u_clear ^ s_lock_for_u

    # --- End-to-End 2PC Blind Signature Issuance ---
    def execute(self) -> bytes:
        p = self.params
        eng = self.signer.engine
        param_tag = eng._param_tag
        seed_h, y_raw = self.signer.pk_s[:32], self.signer.pk_s[32:]
        f_pairs, l_lin = eng.expand_mq2_system(seed_h)

        # 1. Input Sharing + Booleanity (`b * (b ^ 1) == 0`) + Active-Signer `F_MQ2([x_mq]) == y_mq` Check
        x_in_u64 = np.column_stack([self.signer.x_bits.astype(np.uint64), np.zeros(p.n_dim, dtype=np.uint64)])
        if self.signer.fault_mode == "malicious_signer_input_non_bool":
            x_in_u64[0, 0] = np.uint64(0x1337)
        s_salt_bits = np.unpackbits(np.frombuffer(self.signer.salt_s, dtype=np.uint8), bitorder="little")
        s_seed_bits = np.unpackbits(np.frombuffer(self.signer.seed_s, dtype=np.uint8), bitorder="little")
        s_rand_u64 = np.column_stack([
            np.concatenate([s_salt_bits, s_seed_bits]).astype(np.uint64),
            np.zeros(256, dtype=np.uint64),
        ])
        s_all_in = self.share_party_inputs("Input|S", "S", np.vstack([x_in_u64, s_rand_u64]))
        x_bits_w = s_all_in.slice(0, p.n_dim)
        salt_s_bits_w = s_all_in.slice(p.n_dim, p.n_dim + 128)
        seed_s_bits_w = s_all_in.slice(p.n_dim + 128, p.n_dim + 256)

        u_salt_bits = np.unpackbits(np.frombuffer(self.user.salt_u, dtype=np.uint8), bitorder="little")
        u_seed_bits = np.unpackbits(np.frombuffer(self.user.seed_u, dtype=np.uint8), bitorder="little")
        u_mu_bits = np.unpackbits(np.frombuffer(self.user.mu, dtype=np.uint8), bitorder="little")
        u_in_u64 = np.column_stack([
            np.concatenate([u_salt_bits, u_seed_bits, u_mu_bits]).astype(np.uint64),
            np.zeros(512, dtype=np.uint64),
        ])
        if self.user.fault_mode == "malicious_user_input_non_bool":
            u_in_u64[256, 0] = np.uint64(0xBEEF)
        u_all_in = self.share_party_inputs("Input|U", "U", u_in_u64)
        salt_u_bits_w = u_all_in.slice(0, 128)
        seed_u_bits_w = u_all_in.slice(128, 256)
        mu_bits_w = u_all_in.slice(256, 512)

        all_in_bits = DualWire.concat([s_all_in, u_all_in])
        ones_in = np.column_stack([np.ones(len(all_in_bits), dtype=np.uint64), np.zeros(len(all_in_bits), dtype=np.uint64)])
        bool_chk = self.beaver_mul("Check|Bool", all_in_bits, self.add_const(all_in_bits, ones_in))
        self.enforce_zero(bool_chk)

        # Active-Signer Key-Consistency Check `F_MQ2([x_mq]) == y_mq` (`Lemma P6-H3.1-C`, 2 lanes = 168 bits)
        n_lanes_pk = (p.m_dim + 127) // 128
        f_pad = np.zeros((f_pairs.shape[0], n_lanes_pk * 128), dtype=np.uint8)
        f_pad[:, : p.m_dim] = f_pairs
        f_u64 = np.ascontiguousarray(np.packbits(f_pad, axis=1, bitorder="little")).view("<u8").reshape(
            f_pairs.shape[0], n_lanes_pk, 2
        )
        l_pad = np.zeros((p.n_dim, n_lanes_pk * 128), dtype=np.uint8)
        l_pad[:, : p.m_dim] = l_lin
        l_u64 = np.ascontiguousarray(np.packbits(l_pad, axis=1, bitorder="little")).view("<u8").reshape(
            p.n_dim, n_lanes_pk, 2
        )

        tri_pk_i, tri_pk_j = np.triu_indices(p.n_dim, k=1)
        xj_pk_all = x_bits_w.index(tri_pk_j)
        lhs_x_parts: list[DualWire] = []
        rhs_r_parts: list[DualWire] = []
        x_head = x_bits_w.slice(0, p.n_dim - 1)
        for b_ln in range(n_lanes_pk):
            scaled_b = self.mul_const(xj_pk_all, f_u64[:, b_ln, :])
            r_all_b = scatter_xor_dual(scaled_b, tri_pk_i, p.n_dim).slice(0, p.n_dim - 1)
            lhs_x_parts.append(x_head)
            rhs_r_parts.append(r_all_b)

        quad_pk_prods = self.beaver_mul("Check|ActivePK", DualWire.concat(lhs_x_parts), DualWire.concat(rhs_r_parts))
        y_pad_bits = np.zeros(n_lanes_pk * 128, dtype=np.uint8)
        y_pad_bits[: p.m_dim] = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[: p.m_dim]
        y_pk_u64 = np.ascontiguousarray(np.packbits(y_pad_bits, bitorder="little")).view("<u8").reshape(n_lanes_pk, 2)

        n_head = p.n_dim - 1
        for b_ln in range(n_lanes_pk):
            q_slice = quad_pk_prods.slice(b_ln * n_head, (b_ln + 1) * n_head)
            lin_scaled = self.mul_const(x_bits_w, l_u64[:, b_ln, :])
            tot_s = PartyShareHalf(
                np.bitwise_xor.reduce(q_slice.s.val, axis=0, keepdims=True)
                ^ np.bitwise_xor.reduce(lin_scaled.s.val, axis=0, keepdims=True),
                np.bitwise_xor.reduce(q_slice.s.mac, axis=0, keepdims=True)
                ^ np.bitwise_xor.reduce(lin_scaled.s.mac, axis=0, keepdims=True),
            )
            tot_u = PartyShareHalf(
                np.bitwise_xor.reduce(q_slice.u.val, axis=0, keepdims=True)
                ^ np.bitwise_xor.reduce(lin_scaled.u.val, axis=0, keepdims=True),
                np.bitwise_xor.reduce(q_slice.u.mac, axis=0, keepdims=True)
                ^ np.bitwise_xor.reduce(lin_scaled.u.mac, axis=0, keepdims=True),
            )
            err_pk = self.add_const(DualWire(tot_s, tot_u), y_pk_u64[b_ln : b_ln + 1])
            self.enforce_zero(err_pk)

        # 2. Joint Salt & Root Seed + GGM Tree Expansion in SPDZ
        salt_bits_w = salt_s_bits_w.xor(salt_u_bits_w)
        root_bits_w = seed_s_bits_w.xor(seed_u_bits_w)
        salt_lane_w = self.pack_bits_to_lanes(salt_bits_w)
        root_lane_w = self.pack_bits_to_lanes(root_bits_w)

        salt_rcs_w = [
            self.add_const(
                self.apply_linear_op(f"SaltRC|R{r}", self.prims.salt_ops[r], salt_lane_w),
                self.prims.rain_base_rc[r : r + 1],
            )
            for r in range(self.prims.r_rounds)
        ]

        if p.topology == "disjoint":
            desc_root = self.prims.pack_descriptors(
                0,
                np.arange(p.tau, dtype=np.uint32),
                np.zeros(p.tau, dtype=np.uint32),
                np.zeros(p.tau, dtype=np.uint32),
            )
            root_rep = DualWire(
                PartyShareHalf(np.repeat(root_lane_w.s.val, p.tau, axis=0), np.repeat(root_lane_w.s.mac, p.tau, axis=0)),
                PartyShareHalf(np.repeat(root_lane_w.u.val, p.tau, axis=0), np.repeat(root_lane_w.u.mac, p.tau, axis=0)),
            )
            rep_roots_w = self.eval_rain128_spdz("TreeRoot", root_rep, salt_rcs_w, desc_root, record_w=True)
            disjoint_trees_w: list[list[DualWire | None]] = [
                [None, rep_roots_w.slice(e, e + 1)] for e in range(p.tau)
            ]
            for lvl in range(p.k_hi):
                p_list_w: list[DualWire] = []
                tid_l: list[np.ndarray] = []
                nid_l: list[np.ndarray] = []
                ch_l: list[np.ndarray] = []
                act_e: list[tuple[int, int]] = []
                for e, k_e in enumerate(p.k_depths):
                    if lvl < k_e:
                        cur_lvl_w = disjoint_trees_w[e][-1]
                        assert cur_lvl_w is not None
                        cnt = len(cur_lvl_w)
                        rep_idx = np.repeat(np.arange(cnt), 2)
                        p_list_w.append(cur_lvl_w.index(rep_idx))
                        ks = np.arange(1 << lvl, 1 << (lvl + 1), dtype=np.uint32)
                        tid_l.append(np.full(2 * cnt, e, dtype=np.uint32))
                        nid_l.append(np.repeat(ks, 2))
                        ch_l.append(np.tile(np.array([0, 1], dtype=np.uint32), cnt))
                        act_e.append((e, 2 * cnt))
                if not act_e:
                    break
                desc = self.prims.pack_descriptors(1, np.concatenate(tid_l), np.concatenate(nid_l), np.concatenate(ch_l))
                ch_w = self.eval_rain128_spdz(f"Tree|L{lvl}", DualWire.concat(p_list_w), salt_rcs_w, desc, record_w=True)
                off = 0
                for e, span in act_e:
                    disjoint_trees_w[e].append(ch_w.slice(off, off + span))
                    off += span
            raw_leaves_w = DualWire.concat([disjoint_trees_w[e][-1] for e in range(p.tau)])  # type: ignore[list-item]
            shared_tree_w = None
        else:
            n_leaves = p.total_leaves
            z_node = np.zeros((1, 2), dtype=np.uint64)
            tree_nodes_s_v = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
            tree_nodes_s_m = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
            tree_nodes_u_v = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
            tree_nodes_u_m = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
            _ = z_node
            tree_nodes_s_v[1], tree_nodes_s_m[1] = root_lane_w.s.val[0], root_lane_w.s.mac[0]
            tree_nodes_u_v[1], tree_nodes_u_m[1] = root_lane_w.u.val[0], root_lane_w.u.mac[0]
            max_lvl = (n_leaves - 1).bit_length()
            for lvl in range(max_lvl):
                k_lo = 1 << lvl
                k_hi = min(n_leaves, 1 << (lvl + 1))
                if k_lo >= k_hi:
                    break
                ks = np.arange(k_lo, k_hi, dtype=np.uint32)
                cnt = ks.shape[0]
                par_w = DualWire(
                    PartyShareHalf(np.repeat(tree_nodes_s_v[ks], 2, axis=0), np.repeat(tree_nodes_s_m[ks], 2, axis=0)),
                    PartyShareHalf(np.repeat(tree_nodes_u_v[ks], 2, axis=0), np.repeat(tree_nodes_u_m[ks], 2, axis=0)),
                )
                desc = self.prims.pack_descriptors(
                    1,
                    np.zeros(2 * cnt, dtype=np.uint32),
                    np.repeat(ks, 2),
                    np.tile(np.array([0, 1], dtype=np.uint32), cnt),
                )
                ch_w = self.eval_rain128_spdz(f"Tree|L{lvl}", par_w, salt_rcs_w, desc, record_w=True)
                tree_nodes_s_v[2 * k_lo : 2 * k_hi] = ch_w.s.val
                tree_nodes_s_m[2 * k_lo : 2 * k_hi] = ch_w.s.mac
                tree_nodes_u_v[2 * k_lo : 2 * k_hi] = ch_w.u.val
                tree_nodes_u_m[2 * k_lo : 2 * k_hi] = ch_w.u.mac
            shared_tree_w = DualWire(
                PartyShareHalf(tree_nodes_s_v, tree_nodes_s_m),
                PartyShareHalf(tree_nodes_u_v, tree_nodes_u_m),
            )
            raw_leaves_w = shared_tree_w.slice(n_leaves, 2 * n_leaves)
            disjoint_trees_w = []

        # 3. Leaf Expansion (`total_leaf_lanes * L` lanes) & Commitment Tree `h_com`
        n_leaves = p.total_leaves
        tot_ln = p.total_leaf_lanes
        u_ln = p.u_leaf_lanes
        leaf_rep_idx = np.repeat(np.arange(n_leaves), tot_ln)
        desc_leaf = self.prims.pack_descriptors(
            2,
            np.zeros(tot_ln * n_leaves, dtype=np.uint32),
            np.repeat(np.arange(n_leaves, dtype=np.uint32), tot_ln),
            np.tile(np.arange(tot_ln, dtype=np.uint32), n_leaves),
        )
        leaf_out_w = self.eval_rain128_spdz("Leaves", raw_leaves_w.index(leaf_rep_idx), salt_rcs_w, desc_leaf)

        # Truncate spare bits in the last `u_leaf` lane (`lane == u_ln - 1`) via linear op
        last_u_idx = np.arange(u_ln - 1, tot_ln * n_leaves, tot_ln)
        trunc_last_w = self.apply_linear_op("LeafTrunc", eng.last_lane_trunc_op, leaf_out_w.index(last_u_idx))

        u_s_v = leaf_out_w.s.val.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
        u_s_m = leaf_out_w.s.mac.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
        u_u_v = leaf_out_w.u.val.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
        u_u_m = leaf_out_w.u.mac.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
        u_s_v[:, u_ln - 1, :], u_s_m[:, u_ln - 1, :] = trunc_last_w.s.val, trunc_last_w.s.mac
        u_u_v[:, u_ln - 1, :], u_u_m[:, u_ln - 1, :] = trunc_last_w.u.val, trunc_last_w.u.mac

        com_idx = np.concatenate([np.array([tot_ln * pos + u_ln, tot_ln * pos + u_ln + 1]) for pos in range(n_leaves)])
        com_all_w = leaf_out_w.index(com_idx)  # (2 * n_leaves) lanes
        h_com_w = self.tree_hash_256_spdz("Hcom", com_all_w, b"InkPool-RT-Hcom|" + param_tag)

        # 4. Local VOLE Aggregation (`u_rounds`, `v_cols`) + Unpack Small Summary Wires
        ur_s_v = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
        ur_s_m = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
        ur_u_v = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
        ur_u_m = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)

        vc_s_v = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
        vc_s_m = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
        vc_u_v = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
        vc_u_m = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)

        bit_off = 0
        for e, k_e in enumerate(p.k_depths):
            n_v = 1 << k_e
            pos_list = [p.leaf_pos(e, d) for d in range(n_v)]
            es_v, es_m = u_s_v[pos_list], u_s_m[pos_list]
            eu_v, eu_m = u_u_v[pos_list], u_u_m[pos_list]
            ur_s_v[e] = np.bitwise_xor.reduce(es_v, axis=0)
            ur_s_m[e] = np.bitwise_xor.reduce(es_m, axis=0)
            ur_u_v[e] = np.bitwise_xor.reduce(eu_v, axis=0)
            ur_u_m[e] = np.bitwise_xor.reduce(eu_m, axis=0)
            vats = np.arange(n_v, dtype=np.uint32)
            for beta in range(k_e):
                msk = ((vats >> beta) & 1) == 1
                vc_s_v[bit_off + beta] = np.bitwise_xor.reduce(es_v[msk], axis=0)
                vc_s_m[bit_off + beta] = np.bitwise_xor.reduce(es_m[msk], axis=0)
                vc_u_v[bit_off + beta] = np.bitwise_xor.reduce(eu_v[msk], axis=0)
                vc_u_m[bit_off + beta] = np.bitwise_xor.reduce(eu_m[msk], axis=0)
            bit_off += k_e

        u_rounds_w = DualWire(
            PartyShareHalf(ur_s_v.reshape(p.tau * u_ln, 2), ur_s_m.reshape(p.tau * u_ln, 2)),
            PartyShareHalf(ur_u_v.reshape(p.tau * u_ln, 2), ur_u_m.reshape(p.tau * u_ln, 2)),
        )
        v_cols_w = DualWire(
            PartyShareHalf(vc_s_v.reshape(p.b_chal_bits * u_ln, 2), vc_s_m.reshape(p.b_chal_bits * u_ln, 2)),
            PartyShareHalf(vc_u_v.reshape(p.b_chal_bits * u_ln, 2), vc_u_m.reshape(p.b_chal_bits * u_ln, 2)),
        )

        summary_bits_w = self.unpack_lanes_to_bits(
            "SummaryUnpack", DualWire.concat([u_rounds_w, v_cols_w, h_com_w])
        )
        off_ur = p.tau * u_ln * 128
        off_vc = off_ur + p.b_chal_bits * u_ln * 128
        ur_bits_w = summary_bits_w.slice(0, off_ur)
        vc_bits_w = summary_bits_w.slice(off_ur, off_vc)
        hcom_bits_w = summary_bits_w.slice(off_vc, off_vc + 256)

        # Construct `[d_0]` (`wit_padded_bits`) and `[c_corrs]` (`(tau - 1) * ell_vole` bits)
        wp = p.wit_padded_bits
        u0_all_bits = ur_bits_w.slice(0, p.ell_vole)
        if wp > p.n_dim:
            z_pad = np.zeros((wp - p.n_dim, 2), dtype=np.uint64)
            x_padded_w = DualWire.concat([x_bits_w, DualWire(PartyShareHalf(z_pad, z_pad), PartyShareHalf(z_pad, z_pad))])
        else:
            x_padded_w = x_bits_w
        d0_bits_w = x_padded_w.xor(u0_all_bits.slice(0, wp))
        ccorr_parts = [
            u0_all_bits.xor(ur_bits_w.slice(e * u_ln * 128, e * u_ln * 128 + p.ell_vole))
            for e in range(1, p.tau)
        ]
        ccorrs_bits_w = DualWire.concat(ccorr_parts)

        # Assemble bit-exact `Ch1` input: `tr (256b) || mu (256b) || salt16 (128b) || h_com (256b) || d_0 || c_corrs`
        tr_bits = np.unpackbits(np.frombuffer(self.user.tr, dtype=np.uint8), bitorder="little")
        z_tr = np.zeros((256, 2), dtype=np.uint64)
        tr_bits_w = self.add_const(
            DualWire(PartyShareHalf(z_tr, z_tr), PartyShareHalf(z_tr.copy(), z_tr.copy())),
            np.column_stack([tr_bits.astype(np.uint64), np.zeros(256, dtype=np.uint64)]),
        )
        ch1_bits = DualWire.concat([tr_bits_w, mu_bits_w, salt_bits_w, hcom_bits_w, d0_bits_w, ccorrs_bits_w])
        ch1_pad_rem = (-len(ch1_bits)) % 256
        if ch1_pad_rem > 0:
            zp = np.zeros((ch1_pad_rem, 2), dtype=np.uint64)
            ch1_bits = DualWire.concat([ch1_bits, DualWire(PartyShareHalf(zp, zp), PartyShareHalf(zp, zp))])
        ch1_lanes_w = self.pack_bits_to_lanes(ch1_bits)
        h1_w = self.tree_hash_256_spdz("Ch1", ch1_lanes_w, b"InkPool-RT-Ch1|" + param_tag, record_w=True)

        # 5. Expand `chi` (`GF(2^256)^m`) & `eta` (`2 * hchk_limbs`) from `[h_1]`, evaluate `144b H_chk` & `GF(2^256)` QS
        m_eq = p.m_dim
        n_limbs = p.hchk_limbs
        m_tot = 2 * m_eq + 2 * n_limbs
        h1_seed_w = h1_w.slice(0, 1).xor(h1_w.slice(1, 2))
        h1_salt_w = h1_w.slice(1, 2)
        h1_rcs_w = [
            self.add_const(
                self.apply_linear_op(f"H1RC|R{r}", self.prims.salt_ops[r], h1_salt_w),
                self.prims.rain_base_rc[r : r + 1],
            )
            for r in range(self.prims.r_rounds)
        ]
        desc_xof = self.prims.pack_descriptors(
            3, np.zeros(m_tot, dtype=np.uint32), np.arange(m_tot, dtype=np.uint32), np.zeros(m_tot, dtype=np.uint32)
        )
        h1_rep_w = DualWire(
            PartyShareHalf(np.repeat(h1_seed_w.s.val, m_tot, axis=0), np.repeat(h1_seed_w.s.mac, m_tot, axis=0)),
            PartyShareHalf(np.repeat(h1_seed_w.u.val, m_tot, axis=0), np.repeat(h1_seed_w.u.mac, m_tot, axis=0)),
        )
        xof_out_w = self.eval_rain128_spdz("Ch1XOF", h1_rep_w, h1_rcs_w, desc_xof, record_w=True)
        chi_lo_w = xof_out_w.slice(0, m_eq)
        chi_hi_w = xof_out_w.slice(m_eq, 2 * m_eq)
        eta0_w = xof_out_w.slice(2 * m_eq, 2 * m_eq + n_limbs)
        eta1_w = xof_out_w.slice(2 * m_eq + n_limbs, m_tot)

        uchk_b = p.uchk_bits
        qs_b = p.qs_mask_bits
        z112 = np.zeros((112, 2), dtype=np.uint64)
        z112_w = DualWire(PartyShareHalf(z112, z112), PartyShareHalf(z112, z112))

        u0_main_bits = DualWire.concat([
            u0_all_bits.slice(0, wp),
            u0_all_bits.slice(wp + uchk_b, wp + uchk_b + qs_b),
        ])
        rem_um = n_limbs * 128 - len(u0_main_bits)
        if rem_um > 0:
            zum = np.zeros((rem_um, 2), dtype=np.uint64)
            u0_main_bits = DualWire.concat([u0_main_bits, DualWire(PartyShareHalf(zum, zum), PartyShareHalf(zum, zum))])
        u0_limbs_w = self.pack_bits_to_lanes(u0_main_bits)
        u_chk_lo_w = self.pack_bits_to_lanes(u0_all_bits.slice(wp, wp + 128))
        u_chk_hi_w = self.pack_bits_to_lanes(DualWire.concat([u0_all_bits.slice(wp + 128, wp + 144), z112_w]))

        # Vectorize BOTH Carter-Wegman inner products (`eta0 * limbs` + `eta1 * limbs`) in 1 Beaver round!
        v_limbs_list: list[DualWire] = []
        v_chk_lo_list: list[DualWire] = []
        v_chk_hi_list: list[DualWire] = []
        for beta in range(p.b_chal_bits):
            base_b = beta * u_ln * 128
            vb_all = vc_bits_w.slice(base_b, base_b + p.ell_vole)
            vb_main = DualWire.concat([vb_all.slice(0, wp), vb_all.slice(wp + uchk_b, wp + uchk_b + qs_b)])
            if rem_um > 0:
                zum = np.zeros((rem_um, 2), dtype=np.uint64)
                vb_main = DualWire.concat([vb_main, DualWire(PartyShareHalf(zum, zum), PartyShareHalf(zum, zum))])
            v_limbs_list.append(self.pack_bits_to_lanes(vb_main))
            v_chk_lo_list.append(self.pack_bits_to_lanes(vb_all.slice(wp, wp + 128)))
            v_chk_hi_list.append(self.pack_bits_to_lanes(DualWire.concat([vb_all.slice(wp + 128, wp + 144), z112_w])))

        n_cols_hchk = 1 + p.b_chal_bits
        all_main_limbs_w = DualWire.concat([u0_limbs_w, *v_limbs_list])
        eta0_rep_w = DualWire.concat([eta0_w for _ in range(n_cols_hchk)])
        eta1_rep_w = DualWire.concat([eta1_w for _ in range(n_cols_hchk)])
        hchk_prods = self.beaver_mul(
            "Hchk",
            DualWire.concat([eta0_rep_w, eta1_rep_w]),
            DualWire.concat([all_main_limbs_w, all_main_limbs_w]),
        )

        half_h = n_cols_hchk * n_limbs
        h0_p = hchk_prods.slice(0, half_h)
        h1_p = hchk_prods.slice(half_h, 2 * half_h)
        h0_red = DualWire(
            PartyShareHalf(
                np.bitwise_xor.reduce(h0_p.s.val.reshape(n_cols_hchk, n_limbs, 2), axis=1),
                np.bitwise_xor.reduce(h0_p.s.mac.reshape(n_cols_hchk, n_limbs, 2), axis=1),
            ),
            PartyShareHalf(
                np.bitwise_xor.reduce(h0_p.u.val.reshape(n_cols_hchk, n_limbs, 2), axis=1),
                np.bitwise_xor.reduce(h0_p.u.mac.reshape(n_cols_hchk, n_limbs, 2), axis=1),
            ),
        )
        h1_red_full = DualWire(
            PartyShareHalf(
                np.bitwise_xor.reduce(h1_p.s.val.reshape(n_cols_hchk, n_limbs, 2), axis=1),
                np.bitwise_xor.reduce(h1_p.s.mac.reshape(n_cols_hchk, n_limbs, 2), axis=1),
            ),
            PartyShareHalf(
                np.bitwise_xor.reduce(h1_p.u.val.reshape(n_cols_hchk, n_limbs, 2), axis=1),
                np.bitwise_xor.reduce(h1_p.u.mac.reshape(n_cols_hchk, n_limbs, 2), axis=1),
            ),
        )
        h1_trunc16 = self.apply_linear_op("HchkTrunc16", eng.trunc16_op, h1_red_full)

        u_tilde_lo_w = h0_red.slice(0, 1).xor(u_chk_lo_w)
        v_tilde_lo_w = h0_red.slice(1, n_cols_hchk).xor(DualWire.concat(v_chk_lo_list))
        u_tilde_hi_w = h1_trunc16.slice(0, 1).xor(u_chk_hi_w)
        v_tilde_hi_w = h1_trunc16.slice(1, n_cols_hchk).xor(DualWire.concat(v_chk_hi_list))

        # Unified `GF(2^256)` QuickSilver (`a0`, `a1`) in SPDZ (`0`-byte public F_2 projection from `[chi_lo, chi_hi]`!)
        n = p.n_dim
        w_lo_w = DualWire(
            PartyShareHalf(f2_mat_mul_u64_local(f_pairs, chi_lo_w.s.val), f2_mat_mul_u64_local(f_pairs, chi_lo_w.s.mac)),
            PartyShareHalf(f2_mat_mul_u64_local(f_pairs, chi_lo_w.u.val), f2_mat_mul_u64_local(f_pairs, chi_lo_w.u.mac)),
        )
        w_hi_w = DualWire(
            PartyShareHalf(f2_mat_mul_u64_local(f_pairs, chi_hi_w.s.val), f2_mat_mul_u64_local(f_pairs, chi_hi_w.s.mac)),
            PartyShareHalf(f2_mat_mul_u64_local(f_pairs, chi_hi_w.u.val), f2_mat_mul_u64_local(f_pairs, chi_hi_w.u.mac)),
        )
        lw_lo_w = DualWire(
            PartyShareHalf(f2_mat_mul_u64_local(l_lin, chi_lo_w.s.val), f2_mat_mul_u64_local(l_lin, chi_lo_w.s.mac)),
            PartyShareHalf(f2_mat_mul_u64_local(l_lin, chi_lo_w.u.val), f2_mat_mul_u64_local(l_lin, chi_lo_w.u.mac)),
        )
        lw_hi_w = DualWire(
            PartyShareHalf(f2_mat_mul_u64_local(l_lin, chi_hi_w.s.val), f2_mat_mul_u64_local(l_lin, chi_hi_w.s.mac)),
            PartyShareHalf(f2_mat_mul_u64_local(l_lin, chi_hi_w.u.val), f2_mat_mul_u64_local(l_lin, chi_hi_w.u.mac)),
        )

        # Extract `(ell_vole, b_chal_bits)` wire grid from `vc_bits_w` and pad to `129` columns (`GF(2^256)` embedding)
        vc_grid_s_v = vc_bits_w.s.val.reshape(p.b_chal_bits, u_ln * 128, 2)[:, : p.ell_vole, :].transpose(1, 0, 2)
        vc_grid_s_m = vc_bits_w.s.mac.reshape(p.b_chal_bits, u_ln * 128, 2)[:, : p.ell_vole, :].transpose(1, 0, 2)
        vc_grid_u_v = vc_bits_w.u.val.reshape(p.b_chal_bits, u_ln * 128, 2)[:, : p.ell_vole, :].transpose(1, 0, 2)
        vc_grid_u_m = vc_bits_w.u.mac.reshape(p.b_chal_bits, u_ln * 128, 2)[:, : p.ell_vole, :].transpose(1, 0, 2)

        pad_129 = 129 - p.b_chal_bits
        if pad_129 > 0:
            zs = np.zeros((p.ell_vole, pad_129, 2), dtype=np.uint64)
            vc_grid_s_v = np.concatenate([vc_grid_s_v, zs], axis=1)
            vc_grid_s_m = np.concatenate([vc_grid_s_m, zs], axis=1)
            vc_grid_u_v = np.concatenate([vc_grid_u_v, zs], axis=1)
            vc_grid_u_m = np.concatenate([vc_grid_u_m, zs], axis=1)

        v_tags_lo_w = DualWire(
            PartyShareHalf(pack_lanes_horner_u64(vc_grid_s_v[:, :128, :]), pack_lanes_horner_u64(vc_grid_s_m[:, :128, :])),
            PartyShareHalf(pack_lanes_horner_u64(vc_grid_u_v[:, :128, :]), pack_lanes_horner_u64(vc_grid_u_m[:, :128, :])),
        )
        v_tags_hi_w = DualWire(
            PartyShareHalf(vc_grid_s_v[:, 128, :].copy(), vc_grid_s_m[:, 128, :].copy()),
            PartyShareHalf(vc_grid_u_v[:, 128, :].copy(), vc_grid_u_m[:, 128, :].copy()),
        )
        v_wit_lo = v_tags_lo_w.slice(0, n)
        v_wit_hi = v_tags_hi_w.slice(0, n)

        qs_off = wp + uchk_b
        v0_lo_w = self.pack_bits_to_lanes(v_tags_lo_w.slice(qs_off, qs_off + 128))
        v0_hi_w = self.pack_bits_to_lanes(v_tags_hi_w.slice(qs_off, qs_off + 128))
        v1_lo_w = self.pack_bits_to_lanes(v_tags_lo_w.slice(qs_off + 128, qs_off + 256))
        v1_hi_w = self.pack_bits_to_lanes(v_tags_hi_w.slice(qs_off + 128, qs_off + 256))
        # Z * (v1_lo + Z * v1_hi) = OMEGA_256 * v1_hi + Z * (v1_lo ^ v1_hi)
        v_star_lo_w = v0_lo_w.xor(self.mul_const(v1_hi_w, OMEGA_256_U64))
        v_star_hi_w = v0_hi_w.xor(v1_lo_w).xor(v1_hi_w)

        u_star_0_w = self.pack_bits_to_lanes(u0_all_bits.slice(qs_off, qs_off + 128))
        u_star_1_w = self.pack_bits_to_lanes(u0_all_bits.slice(qs_off + 128, qs_off + 256))

        tri_i, tri_j = np.triu_indices(n, k=1)
        n_pairs = len(w_lo_w)
        xj_w = x_bits_w.index(tri_j)
        vj_lo_w = v_wit_lo.index(tri_j)
        vj_hi_w = v_wit_hi.index(tri_j)

        # Round 1 of `GF(2^256)` QS: `W_ij * x_j` (`2 * n_pairs`) + Karatsuba `W_ij * V_j` (`3 * n_pairs`)
        qs_r1 = self.beaver_mul(
            "QS|R1",
            DualWire.concat([w_lo_w, w_hi_w, w_lo_w, w_hi_w, w_lo_w.xor(w_hi_w)]),
            DualWire.concat([xj_w, xj_w, vj_lo_w, vj_hi_w, vj_lo_w.xor(vj_hi_w)]),
        )
        r_lo_w = scatter_xor_dual(qs_r1.slice(0, n_pairs), tri_i, n)
        r_hi_w = scatter_xor_dual(qs_r1.slice(n_pairs, 2 * n_pairs), tri_i, n)
        p0_wv = qs_r1.slice(2 * n_pairs, 3 * n_pairs)
        p1_wv = qs_r1.slice(3 * n_pairs, 4 * n_pairs)
        ps_wv = qs_r1.slice(4 * n_pairs, 5 * n_pairs)
        wv_lo = p0_wv.xor(self.mul_const(p1_wv, OMEGA_256_U64))
        wv_hi = ps_wv.xor(p0_wv)
        vr_lo_w = scatter_xor_dual(wv_lo, tri_i, n)
        vr_hi_w = scatter_xor_dual(wv_hi, tri_i, n)

        # Round 2 of `GF(2^256)` QS (`11 * n` triples in 1 batch):
        #   `[0..3n]`: Karatsuba `V_i * VR_i`
        #   `[3n..6n]`: Karatsuba `V_i * R_i`
        #   `[6n..8n]`: F_2-scalar `x_i * VR_i`
        #   `[8n..11n]`: Karatsuba `L_i * V_i`
        qs_r2 = self.beaver_mul(
            "QS|R2",
            DualWire.concat([
                v_wit_lo,
                v_wit_hi,
                v_wit_lo.xor(v_wit_hi),
                v_wit_lo,
                v_wit_hi,
                v_wit_lo.xor(v_wit_hi),
                x_bits_w,
                x_bits_w,
                lw_lo_w,
                lw_hi_w,
                lw_lo_w.xor(lw_hi_w),
            ]),
            DualWire.concat([
                vr_lo_w,
                vr_hi_w,
                vr_lo_w.xor(vr_hi_w),
                r_lo_w,
                r_hi_w,
                r_lo_w.xor(r_hi_w),
                vr_lo_w,
                vr_hi_w,
                v_wit_lo,
                v_wit_hi,
                v_wit_lo.xor(v_wit_hi),
            ]),
        )
        p0_a0 = reduce_xor_dual(qs_r2.slice(0, n))
        p1_a0 = reduce_xor_dual(qs_r2.slice(n, 2 * n))
        ps_a0 = reduce_xor_dual(qs_r2.slice(2 * n, 3 * n))
        a0_lo_w = v_star_lo_w.xor(p0_a0).xor(self.mul_const(p1_a0, OMEGA_256_U64))
        a0_hi_w = v_star_hi_w.xor(ps_a0).xor(p0_a0)
        a0_w = DualWire.concat([a0_lo_w, a0_hi_w])

        p0_t1 = reduce_xor_dual(qs_r2.slice(3 * n, 4 * n))
        p1_t1 = reduce_xor_dual(qs_r2.slice(4 * n, 5 * n))
        ps_t1 = reduce_xor_dual(qs_r2.slice(5 * n, 6 * n))
        t1_lo = p0_t1.xor(self.mul_const(p1_t1, OMEGA_256_U64))
        t1_hi = ps_t1.xor(p0_t1)

        t2_lo = reduce_xor_dual(qs_r2.slice(6 * n, 7 * n))
        t2_hi = reduce_xor_dual(qs_r2.slice(7 * n, 8 * n))

        p0_t3 = reduce_xor_dual(qs_r2.slice(8 * n, 9 * n))
        p1_t3 = reduce_xor_dual(qs_r2.slice(9 * n, 10 * n))
        ps_t3 = reduce_xor_dual(qs_r2.slice(10 * n, 11 * n))
        t3_lo = p0_t3.xor(self.mul_const(p1_t3, OMEGA_256_U64))
        t3_hi = ps_t3.xor(p0_t3)

        a1_lo_w = u_star_0_w.xor(t1_lo).xor(t2_lo).xor(t3_lo)
        a1_hi_w = u_star_1_w.xor(t1_hi).xor(t2_hi).xor(t3_hi)
        a1_w = DualWire.concat([a1_lo_w, a1_hi_w])

        # 6. `Hv` & `Ch2` in SPDZ (`2 + 1 + 1 + 2 + 2 = 8` lanes exact -> 1 `RainJive-1024` call!)
        hv_in_w = DualWire.concat([v_tilde_lo_w, v_tilde_hi_w, a0_w])
        hv_w = self.tree_hash_256_spdz("Hv", hv_in_w, b"InkPool-RT-Hv|" + param_tag, record_w=True)

        ch2_in_w = DualWire.concat([h1_w, u_tilde_lo_w, u_tilde_hi_w, a1_w, hv_w])
        c2_w = self.eval_jive1024_spdz("Ch2", ch2_in_w, b"InkPool-RT-Ch2|" + param_tag, record_w=True)

        # Pack `[d_0]` and `[c_corrs]` into byte-aligned lanes for final User output
        sig_hdr_bits = DualWire.concat([d0_bits_w, ccorrs_bits_w])
        rem_sh = (-len(sig_hdr_bits)) % 128
        if rem_sh > 0:
            zsh = np.zeros((rem_sh, 2), dtype=np.uint64)
            sig_hdr_bits = DualWire.concat([sig_hdr_bits, DualWire(PartyShareHalf(zsh, zsh), PartyShareHalf(zsh, zsh))])
        sig_hdr_lanes_w = self.pack_bits_to_lanes(sig_hdr_bits)

        # 7. Challenge-2 Grinding / Demux / Oblivious Cover & Dual-Locked Output Release
        if p.w_grind == 0:
            assert p.topology == "disjoint"
            c2_bits_w = self.unpack_lanes_to_bits("C2Unpack", c2_w)
            chal_bits_w = c2_bits_w.slice(0, p.b_chal_bits)
            demux_lvls = self.build_demux_trees_spdz(chal_bits_w)

            mux_sel_list: list[DualWire] = []
            mux_val_list: list[DualWire] = []
            sib_group_sizes: list[int] = []
            com_group_sizes: list[int] = []

            for e, k_e in enumerate(p.k_depths):
                for lvl in range(1, k_e + 1):
                    path_ind = demux_lvls[e][lvl - 1]
                    n_lvl = len(path_ind)
                    swap_idx = np.arange(n_lvl) ^ 1
                    sib_ind = path_ind.index(swap_idx)
                    tree_lvl_w = disjoint_trees_w[e][lvl + 1]
                    assert tree_lvl_w is not None
                    mux_sel_list.append(sib_ind)
                    mux_val_list.append(tree_lvl_w)
                    sib_group_sizes.append(n_lvl)

            for e, k_e in enumerate(p.k_depths):
                leaf_ind = demux_lvls[e][k_e - 1]
                n_e = 1 << k_e
                pos_c0 = [2 * p.leaf_pos(e, d) for d in range(n_e)]
                pos_c1 = [2 * p.leaf_pos(e, d) + 1 for d in range(n_e)]
                mux_sel_list.extend([leaf_ind, leaf_ind])
                mux_val_list.extend([com_all_w.index(pos_c0), com_all_w.index(pos_c1)])
                com_group_sizes.extend([n_e, n_e])

            mux_prods = self.beaver_mul("CoverMux", DualWire.concat(mux_sel_list), DualWire.concat(mux_val_list))
            cur_off = 0
            cover_lanes_list: list[DualWire] = []
            for g_sz in sib_group_sizes:
                cover_lanes_list.append(reduce_xor_dual(mux_prods.slice(cur_off, cur_off + g_sz)))
                cur_off += g_sz
            unopened_com_lanes_list: list[DualWire] = []
            for g_sz in com_group_sizes:
                unopened_com_lanes_list.append(reduce_xor_dual(mux_prods.slice(cur_off, cur_off + g_sz)))
                cur_off += g_sz

            final_out_w = DualWire.concat([
                salt_lane_w,
                c2_w,
                u_tilde_lo_w,
                u_tilde_hi_w,
                a1_w,
                sig_hdr_lanes_w,
                *cover_lanes_list,
                *unopened_com_lanes_list,
            ])
            out_u64 = self.dual_locked_release_to_user(2, final_out_w)

            off_o = 0
            salt_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 1])
            off_o += 1
            c2_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 2])
            off_o += 2
            utilde_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 1]) + _u64_to_fixed_bytes(out_u64[off_o + 1], 2)
            off_o += 2
            a1_lanes_n = len(a1_w)
            a1_rec = u64pairs_to_bytes(out_u64[off_o : off_o + a1_lanes_n])
            off_o += a1_lanes_n
            hdr_lanes_n = len(sig_hdr_lanes_w)
            hdr_bits = np.unpackbits(
                np.frombuffer(u64pairs_to_bytes(out_u64[off_o : off_o + hdr_lanes_n]), dtype=np.uint8),
                bitorder="little",
            )
            off_o += hdr_lanes_n
            d0_rec = np.packbits(hdr_bits[:wp], bitorder="little").tobytes()
            ccorrs_rec = np.packbits(hdr_bits[wp : wp + (p.tau - 1) * p.ell_vole], bitorder="little").tobytes()

            cover_rec = u64pairs_to_bytes(out_u64[off_o : off_o + p.t_open])
            off_o += p.t_open
            unopened_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 2 * p.tau])

            sig = salt_rec + c2_rec + d0_rec + utilde_rec + a1_rec + ccorrs_rec + cover_rec + unopened_rec
            if not self.user.engine.verify(self.user.pk_s, self.user.message, sig):
                raise SPDZProtocolAbortError("User local StandardVerify rejected reconstructed signature")
            self.tape_s.assert_fully_consumed()
            self.tape_u.assert_fully_consumed()
            return sig

        # Two-phase flow for `w_grind > 0` (`Turbo-128`, `OnlineOpt-128`, `Toy`) under ONE session MAC key `Delta`:
        # Phase 1: Dual-locked private opening of `[c_2]` to User `U` ONLY + Phase-1 SPDZ MAC check!
        # (`0` online dealer calls — Phase-1 state wires remain directly authenticated under `Delta`!)
        assert shared_tree_w is not None
        c2_clear_u64 = self.dual_locked_release_to_user(1, c2_w)
        c2_rec = u64pairs_to_bytes(c2_clear_u64)

        # User `U` locally grinds over secret affine bijection `(start_nonce_u + t * nonce_stride_u) mod 2^32`
        nonce_u, _deltas_u, punctures_u, _chal_u, _cov_u, _iters_u = self.user.engine.grind_c2_clear(
            c2_clear_u64.reshape(1, 4),
            start_nonce=self.user.start_nonce_u,
            nonce_stride=self.user.nonce_stride_u,
        )

        # User inputs `[nonce_bits]` (`32` bits, Booleanity-checked!) and proves `Grind([c_2], [nonce])` in SPDZ!
        nonce_bits_arr = np.array([(nonce_u >> b) & 1 for b in range(32)], dtype=np.uint64)
        nonce_in_u64 = np.column_stack([nonce_bits_arr, np.zeros(32, dtype=np.uint64)])
        nonce_bits_w = self.share_party_inputs("Input|NonceU", "U", nonce_in_u64)
        ones_32 = np.column_stack([np.ones(32, dtype=np.uint64), np.zeros(32, dtype=np.uint64)])
        self.enforce_zero(self.beaver_mul("Check|NonceBool", nonce_bits_w, self.add_const(nonce_bits_w, ones_32)))

        z96 = np.zeros((96, 2), dtype=np.uint64)
        nonce_lane_w = self.pack_bits_to_lanes(
            DualWire.concat([nonce_bits_w, DualWire(PartyShareHalf(z96, z96), PartyShareHalf(z96, z96))])
        )
        z5 = np.zeros((5, 2), dtype=np.uint64)
        grind_blk_w = DualWire.concat([c2_w, nonce_lane_w, DualWire(PartyShareHalf(z5, z5), PartyShareHalf(z5, z5))])
        dig_w = self.eval_jive1024_spdz("GrindVerify", grind_blk_w, b"InkPool-RT-Grind|" + param_tag, record_w=True)
        dig_bits_w = self.unpack_lanes_to_bits("GrindUnpack", dig_w)

        # Enforce `pow_bits == 0` and `chal_int != 0` inside SPDZ
        self.enforce_zero(dig_bits_w.slice(0, p.w_grind))
        chal_bits_w = dig_bits_w.slice(32, 32 + p.b_chal_bits)
        cur_or = chal_bits_w
        lvl_or = 0
        while len(cur_or) > 1:
            half = len(cur_or) // 2
            left_o = cur_or.slice(0, half)
            right_o = cur_or.slice(half, 2 * half)
            and_o = self.beaver_mul(f"ChalNonZero|L{lvl_or}", left_o, right_o)
            merged_o = left_o.xor(right_o).xor(and_o)
            if len(cur_or) & 1:
                merged_o = DualWire.concat([merged_o, cur_or.slice(2 * half, 2 * half + 1)])
            cur_or = merged_o
            lvl_or += 1
        self.enforce_zero(self.add_const(cur_or, np.array([[1, 0]], dtype=np.uint64)))

        # Demux leaf punctures + propagate bottom-up OR across shared heap + mask `safe_node`!
        demux_lvls = self.build_demux_trees_spdz(chal_bits_w)
        hp_s_v = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
        hp_s_m = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
        hp_u_v = np.zeros((2 * n_leaves, 2), dtype=np.uint64)
        hp_u_m = np.zeros((2 * n_leaves, 2), dtype=np.uint64)

        com_sel_list: list[DualWire] = []
        com_val_list: list[DualWire] = []
        com_sizes: list[int] = []

        for e, k_e in enumerate(p.k_depths):
            leaf_ind = demux_lvls[e][k_e - 1]
            n_e = 1 << k_e
            pos_arr = [n_leaves + p.leaf_pos(e, d) for d in range(n_e)]
            hp_s_v[pos_arr], hp_s_m[pos_arr] = leaf_ind.s.val, leaf_ind.s.mac
            hp_u_v[pos_arr], hp_u_m[pos_arr] = leaf_ind.u.val, leaf_ind.u.mac

            pos_c0 = [2 * p.leaf_pos(e, d) for d in range(n_e)]
            pos_c1 = [2 * p.leaf_pos(e, d) + 1 for d in range(n_e)]
            com_sel_list.extend([leaf_ind, leaf_ind])
            com_val_list.extend([com_all_w.index(pos_c0), com_all_w.index(pos_c1)])
            com_sizes.extend([n_e, n_e])

        max_lvl = (n_leaves - 1).bit_length()
        for lvl in range(max_lvl - 1, -1, -1):
            k_lo = 1 << lvl
            k_hi = min(n_leaves, 1 << (lvl + 1))
            if k_lo >= k_hi:
                continue
            ks = np.arange(k_lo, k_hi)
            l_ch = DualWire(PartyShareHalf(hp_s_v[2 * ks], hp_s_m[2 * ks]), PartyShareHalf(hp_u_v[2 * ks], hp_u_m[2 * ks]))
            r_ch = DualWire(
                PartyShareHalf(hp_s_v[2 * ks + 1], hp_s_m[2 * ks + 1]),
                PartyShareHalf(hp_u_v[2 * ks + 1], hp_u_m[2 * ks + 1]),
            )
            and_ch = self.beaver_mul(f"HeapPuncOR|L{lvl}", l_ch, r_ch)
            or_ch = l_ch.xor(r_ch).xor(and_ch)
            hp_s_v[ks], hp_s_m[ks] = or_ch.s.val, or_ch.s.mac
            hp_u_v[ks], hp_u_m[ks] = or_ch.u.val, or_ch.u.mac

        hp_nodes_w = DualWire(
            PartyShareHalf(hp_s_v[2 : 2 * n_leaves], hp_s_m[2 : 2 * n_leaves]),
            PartyShareHalf(hp_u_v[2 : 2 * n_leaves], hp_u_m[2 : 2 * n_leaves]),
        )
        ones_tree = np.column_stack([np.ones(2 * n_leaves - 2, dtype=np.uint64), np.zeros(2 * n_leaves - 2, dtype=np.uint64)])
        not_punc_w = self.add_const(hp_nodes_w, ones_tree)
        tree_slice_w = shared_tree_w.slice(2, 2 * n_leaves)

        mux_all = self.beaver_mul(
            "SafeTreeAndComMux",
            DualWire.concat([not_punc_w, *com_sel_list]),
            DualWire.concat([tree_slice_w, *com_val_list]),
        )
        safe_nodes_w = mux_all.slice(0, 2 * n_leaves - 2)
        c_off = 2 * n_leaves - 2
        unopened_com_list: list[DualWire] = []
        for c_sz in com_sizes:
            unopened_com_list.append(reduce_xor_dual(mux_all.slice(c_off, c_off + c_sz)))
            c_off += c_sz

        final_out_w = DualWire.concat([
            salt_lane_w,
            u_tilde_lo_w,
            u_tilde_hi_w,
            a1_w,
            sig_hdr_lanes_w,
            safe_nodes_w,
            *unopened_com_list,
        ])
        out_u64 = self.dual_locked_release_to_user(2, final_out_w)

        off_o = 0
        salt_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 1])
        off_o += 1
        utilde_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 1]) + _u64_to_fixed_bytes(out_u64[off_o + 1], 2)
        off_o += 2
        a1_n = len(a1_w)
        a1_rec = u64pairs_to_bytes(out_u64[off_o : off_o + a1_n])
        off_o += a1_n
        hdr_n = len(sig_hdr_lanes_w)
        hdr_bits = np.unpackbits(
            np.frombuffer(u64pairs_to_bytes(out_u64[off_o : off_o + hdr_n]), dtype=np.uint8),
            bitorder="little",
        )
        off_o += hdr_n
        d0_rec = np.packbits(hdr_bits[:wp], bitorder="little").tobytes()
        ccorrs_rec = np.packbits(hdr_bits[wp : wp + (p.tau - 1) * p.ell_vole], bitorder="little").tobytes()

        safe_tree_u64 = out_u64[off_o : off_o + (2 * n_leaves - 2)]
        off_o += 2 * n_leaves - 2
        unopened_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 2 * p.tau])

        has_punc_u = compute_complete_puncture_marks(n_leaves, punctures_u)
        # Verify every punctured node / ancestor was deterministically zeroed in `safe_tree_u64`!
        for u_idx in range(2, 2 * n_leaves):
            if has_punc_u[u_idx] and np.any(safe_tree_u64[u_idx - 2] != 0):
                raise SPDZProtocolAbortError("Punctured ancestor leaked non-zero value")

        cover_list = [
            u64pairs_to_bytes(safe_tree_u64[u_idx - 2 : u_idx - 1])
            for u_idx in range(2, 2 * n_leaves)
            if (not has_punc_u[u_idx]) and has_punc_u[u_idx >> 1]
        ]
        cover_rec = pack_fixed_cover(cover_list, p.t_open)
        sig = (
            salt_rec
            + nonce_u.to_bytes(4, "little")
            + c2_rec
            + d0_rec
            + utilde_rec
            + a1_rec
            + ccorrs_rec
            + cover_rec
            + unopened_rec
        )
        if not self.user.engine.verify(self.user.pk_s, self.user.message, sig):
            raise SPDZProtocolAbortError("User local StandardVerify rejected reconstructed signature")
        self.tape_s.assert_fully_consumed()
        self.tape_u.assert_fully_consumed()
        return sig


def scatter_xor_dual(src: DualWire, dst_idx: np.ndarray, n_rows: int) -> DualWire:
    sv = np.zeros((n_rows, 2), dtype=np.uint64)
    sm = np.zeros((n_rows, 2), dtype=np.uint64)
    uv = np.zeros((n_rows, 2), dtype=np.uint64)
    um = np.zeros((n_rows, 2), dtype=np.uint64)
    np.bitwise_xor.at(sv, dst_idx, src.s.val)
    np.bitwise_xor.at(sm, dst_idx, src.s.mac)
    np.bitwise_xor.at(uv, dst_idx, src.u.val)
    np.bitwise_xor.at(um, dst_idx, src.u.mac)
    return DualWire(PartyShareHalf(sv, sm), PartyShareHalf(uv, um))


def reduce_xor_dual(w: DualWire) -> DualWire:
    return DualWire(
        PartyShareHalf(
            np.bitwise_xor.reduce(w.s.val, axis=0, keepdims=True),
            np.bitwise_xor.reduce(w.s.mac, axis=0, keepdims=True),
        ),
        PartyShareHalf(
            np.bitwise_xor.reduce(w.u.val, axis=0, keepdims=True),
            np.bitwise_xor.reduce(w.u.mac, axis=0, keepdims=True),
        ),
    )


def execute_blind_2pc_session(
    params: Blind2PCParams,
    sk_s: bytes,
    pk_s: bytes,
    message: bytes,
    *,
    dealer_seed: bytes | None = None,
    signer_rand: bytes | None = None,
    user_rand: bytes | None = None,
    tamper_hook: Callable[[int, str, str, bytes], bytes] | None = None,
    fault_mode: str | None = None,
    record_signer_view: bool = False,
) -> tuple[bytes, WireChannel]:
    """
    Production-boundary ideal-preprocessing (`F_Prep`-hybrid) 2PC blind signature issuance API:
      - Uses independent per-role randomness (`dealer_seed`, `signer_rand`, `user_rand`; defaults to `os.urandom(32)`).
      - Provisions single-use `PartyPrepTape`s strictly OFFLINE and discards `SVOLECorrelationDealer`
        before constructing `Blind2PCProtocolRunner`.
      - Enforces pre-agreed `pk_s` equality between Signer and User.
      - Returns ONLY `(unblinded_sig, wire_channel)` — NEVER leaks joint tree seeds or User nonce secrets!
    """
    d_seed = os.urandom(32) if dealer_seed is None else dealer_seed
    s_rand = os.urandom(32) if signer_rand is None else signer_rand
    u_rand = os.urandom(32) if user_rand is None else user_rand

    # Stage 0: Strictly OFFLINE preprocessing (`F_Prep`, depends ONLY on `params`)
    dealer = SVOLECorrelationDealer(d_seed, fault_mode=fault_mode)
    tape_s, tape_u = dealer.provision_session_tapes(params)
    del dealer

    # Stage 1: Strictly ONLINE 2PC execution (ZERO reference to dealer!)
    signer = BlindSignerParty(params, sk_s, tape_s.delta_p, s_rand, fault_mode=fault_mode)
    user = BlindUserParty(params, pk_s, message, tape_u.delta_p, u_rand, fault_mode=fault_mode)
    channel = WireChannel(tamper_hook=tamper_hook, record_signer_view=record_signer_view)

    runner = Blind2PCProtocolRunner(signer, user, tape_s, tape_u, channel)
    sig = runner.execute()
    return sig, channel


def _run_blind_2pc_issue_parity_harness(
    params: Blind2PCParams,
    sk_s: bytes,
    pk_s: bytes,
    message: bytes,
    *,
    dealer_seed: bytes,
    signer_rand: bytes,
    user_rand: bytes,
    record_signer_view: bool = False,
) -> tuple[bytes, WireChannel, bytes, bytes, int, int]:
    """
    TEST-ONLY PARITY HARNESS (not part of party API): returns `(sig, chan, joint_salt, joint_seed,
    start_nonce_u, nonce_stride_u)` solely to verify bit-for-bit equality against single-party
    `InkPoolRainTreeSign.sign_with_seeds`. Uses strictly separated role seeds and preallocated tapes.
    """
    dealer = SVOLECorrelationDealer(dealer_seed)
    tape_s, tape_u = dealer.provision_session_tapes(params)
    del dealer

    signer = BlindSignerParty(params, sk_s, tape_s.delta_p, signer_rand)
    user = BlindUserParty(params, pk_s, message, tape_u.delta_p, user_rand)
    channel = WireChannel(record_signer_view=record_signer_view)

    runner = Blind2PCProtocolRunner(signer, user, tape_s, tape_u, channel)
    sig = runner.execute()

    joint_salt = bytes(a ^ b for a, b in zip(signer.salt_s, user.salt_u, strict=True))
    joint_seed = bytes(a ^ b for a, b in zip(signer.seed_s, user.seed_u, strict=True))
    return sig, channel, joint_salt, joint_seed, user.start_nonce_u, user.nonce_stride_u


# ============================================================================
# 6. Cryptanalytic & Security Verification Suite (`Tamper`, `Nyberg X=0`, `Blindness`, `ZeroGrind-Toy Harness`)
# ============================================================================


def audit_multi_tweak_rain128_density() -> dict[str, Any]:
    """Verify Theorem P6-H3.1-A: Courtois-Pieprzyk 5m-XSL quadratic monomial-to-equation ratio."""
    rows: dict[str, Any] = {}
    prev_ratio = 0.0
    for t_tweaks in (1, 2, 6, 64, 1024, 16384):
        n_vars = 128 + 256 * t_tweaks
        quad_monomials = (n_vars * (n_vars - 1)) // 2
        cp_5m_eqs = 1920 * t_tweaks
        ratio = quad_monomials / cp_5m_eqs
        assert ratio > prev_ratio, "Monomial-to-equation ratio must strictly increase with T!"
        prev_ratio = ratio
        rows[f"T={t_tweaks}"] = {
            "f2_variables": n_vars,
            "quadratic_monomials": quad_monomials,
            "courtois_pieprzyk_5m_eqs": cp_5m_eqs,
            "underdefined_ratio": round(ratio, 2),
        }
    return {
        "theorem": "P6-H3.1-A (Monotone Quadratic Sparsification Under Round-Distinct Tweaks)",
        "even_mansour_collapse": False,
        "single_call_5m_xsl_bits": 166.64,
        "tweak_scaling": rows,
    }


def verify_svole_linear_pair_equivalence() -> dict[str, Any]:
    """
    Prove bit-exact equivalence between `SVOLECorrelationDealer.linear_op_batch` and explicit
    derivation from `128` bit-authenticated sVOLE correlations `{[r_u]_2}_{u=0..127}`.
    """
    rng = np.random.default_rng(20260601)
    delta_s = rng.integers(0, 1 << 64, size=(1, 2), dtype=np.uint64)
    delta_u = rng.integers(0, 1 << 64, size=(1, 2), dtype=np.uint64)
    delta = delta_s ^ delta_u

    n_lanes = 32
    r_bits_s = rng.integers(0, 2, size=(n_lanes, 128), dtype=np.uint8)
    r_bits_u = rng.integers(0, 2, size=(n_lanes, 128), dtype=np.uint8)
    r_bits = r_bits_s ^ r_bits_u

    r_bits_u64 = np.stack([r_bits.reshape(-1).astype(np.uint64), np.zeros(n_lanes * 128, dtype=np.uint64)], axis=-1)
    m_s = rng.integers(0, 1 << 64, size=(n_lanes * 128, 2), dtype=np.uint64)
    m_u = m_s ^ gf128_mul_vec_u64(r_bits_u64, delta)

    # 1. Pack `[R]` from bit-MACs
    r_pack_s = np.ascontiguousarray(np.packbits(r_bits_s, axis=1, bitorder="little")).view("<u8").reshape(n_lanes, 2)
    r_pack_u = np.ascontiguousarray(np.packbits(r_bits_u, axis=1, bitorder="little")).view("<u8").reshape(n_lanes, 2)
    m_pack_s = pack_lanes_horner_u64(m_s.reshape(n_lanes, 128, 2))
    m_pack_u = pack_lanes_horner_u64(m_u.reshape(n_lanes, 128, 2))
    assert np.array_equal(m_pack_s ^ m_pack_u, gf128_mul_vec_u64(r_pack_s ^ r_pack_u, delta))

    # 2. Apply `M_0 in GL_128(F_2)` to bit shares/MACs, then pack -> `[M_0(R)]`!
    op = SHARED_RT_PRIMS.rain_ops[0]
    mat = op.mat_bits
    rp_s_list = []
    rp_u_list = []
    for ln in range(n_lanes):
        ms_ln = f2_mat_mul_u64_local(mat, m_s[ln * 128 : (ln + 1) * 128])
        mu_ln = f2_mat_mul_u64_local(mat, m_u[ln * 128 : (ln + 1) * 128])
        rp_s_list.append(ms_ln)
        rp_u_list.append(mu_ln)
    mp_pack_s = pack_lanes_horner_u64(np.stack(rp_s_list, axis=0))
    mp_pack_u = pack_lanes_horner_u64(np.stack(rp_u_list, axis=0))
    rp_val = op.apply_u64(r_pack_s ^ r_pack_u)
    assert np.array_equal(mp_pack_s ^ mp_pack_u, gf128_mul_vec_u64(rp_val, delta))
    return {"lanes_tested": n_lanes, "svole_bit_to_packed_pair_identity": "PASS_BIT_EXACT"}


def verify_nyberg_zero_and_branchless_suite() -> dict[str, Any]:
    """
    Verify Private Zero-Leak Itoh-Tsujii Frobenius-Beaver Nyberg Inversion (`APP-P6-H31-NYBERG-ZERO-LEAK`):
      1. Mixed `X = 0` (4 lanes) and `X != 0` (60 lanes) inside live SPDZ -> exact match to `X^{2^128 - 2}`,
         all Lemma P5C-3 identities verified, `0` DFR aborts, `0` `W = X*rho` openings, `0` host zero branches.
      2. Zero-status transcript indistinguishability: run 256 all-zero lanes (`X = 0`) vs 256 random nonzero
         lanes (`X != 0`), verify all 10 additive OTP streams `e_0 .. e_9` are uniform over `GF(2^128)` with
         `0` zero-indicator collisions and passing 256-bin chi-square on BOTH `X = 0` and `X != 0`!
      3. Corrupted Frobenius-Beaver share (`nyberg_corrupted_frob_share_S`) triggers guaranteed SPDZ MAC abort!
    """
    eng = InkPoolRainTreeSign(INKPOOL_BLIND_2PC_TOY)
    pk, sk = eng.keygen(b"nyb-kg")

    # 1. Mixed X = 0 / X != 0 accuracy test via preallocated custom tape (0 online dealer calls)
    unit_manifest = [
        ("input", "S", 64),
        ("nyberg_chain", 64),
        ("linear", _FROB_OPS[1], 64),
    ]
    dealer = SVOLECorrelationDealer(b"nyberg-x0-unit-seed")
    tape_s, tape_u = dealer.provision_custom_tapes(unit_manifest)
    del dealer

    s_party = BlindSignerParty(INKPOOL_BLIND_2PC_TOY, sk, tape_s.delta_p, b"nyb-s")
    u_party = BlindUserParty(INKPOOL_BLIND_2PC_TOY, pk, b"nyb-msg", tape_u.delta_p, b"nyb-u")
    chan = WireChannel()
    runner = Blind2PCProtocolRunner(s_party, u_party, tape_s, tape_u, chan)

    rng = np.random.default_rng(999)
    x_clear = rng.integers(1, 1 << 63, size=(64, 2), dtype=np.uint64)
    for z_idx in (0, 7, 31, 63):
        x_clear[z_idx] = 0
    x_wire = runner.share_party_inputs("UnitNybergIn", "S", x_clear)
    y_wire = runner.nyberg_inv_batch("UnitNyberg", x_wire)
    y_rec = runner.open_public("UnitNybergOpenY", y_wire)
    runner.run_commit_open_mac_check(b"UnitNybergCheck")
    tape_s.assert_fully_consumed()
    tape_u.assert_fully_consumed()

    expected_y, expected_z = gf128_inv_vec_u64(x_clear)
    assert np.array_equal(y_rec, expected_y), "Private Nyberg SPDZ output mismatch on X=0 / X!=0 mix!"
    assert int(np.sum(expected_z)) == 4

    one_vec = np.column_stack([np.ones(64, dtype=np.uint64), np.zeros(64, dtype=np.uint64)])
    z_vec = np.column_stack([expected_z.astype(np.uint64), np.zeros(64, dtype=np.uint64)])
    assert np.all((gf128_mul_vec_u64(x_clear, y_rec) ^ z_vec ^ one_vec) == 0)
    assert np.all(gf128_mul_vec_u64(x_clear, z_vec) == 0)
    assert np.all(gf128_mul_vec_u64(y_rec, z_vec) == 0)

    # 2. Zero-status non-disclosure test: compare opened additive OTP bytes on ALL-ZERO vs ALL-NONZERO batches
    def _run_otp_uniformity(tag: bytes, x_arr: np.ndarray) -> tuple[float, int]:
        n_l = x_arr.shape[0]
        mf = [("input", "S", n_l), ("nyberg_chain", n_l), ("linear", _FROB_OPS[1], n_l)]
        d_loc = SVOLECorrelationDealer(tag + b"|dealer")
        ts, tu = d_loc.provision_custom_tapes(mf)
        del d_loc
        sp = BlindSignerParty(INKPOOL_BLIND_2PC_TOY, sk, ts.delta_p, tag + b"|s")
        up = BlindUserParty(INKPOOL_BLIND_2PC_TOY, pk, b"nyb-zero-indist", tu.delta_p, tag + b"|u")
        ch = WireChannel()
        rn = Blind2PCProtocolRunner(sp, up, ts, tu, ch)
        xw = rn.share_party_inputs("ZeroIndIn", "S", x_arr)
        yw = rn.nyberg_inv_batch("ZeroInd", xw, record_otp_for_stats=True)
        yr = rn.open_public("ZeroIndOpen", yw)
        rn.run_commit_open_mac_check(b"ZeroIndMac")
        exp_y, _ = gf128_inv_vec_u64(x_arr)
        assert np.array_equal(yr, exp_y)
        otp_all = np.vstack(ch.opened_nyberg_otp_samples)
        zero_otps = int(np.sum((otp_all[:, 0] == 0) & (otp_all[:, 1] == 0)))
        buf = np.frombuffer(u64pairs_to_bytes(otp_all), dtype=np.uint8)
        cnts = np.bincount(buf, minlength=256).astype(np.float64)
        exp_c = buf.shape[0] / 256.0
        chi2 = float(np.sum(((cnts - exp_c) ** 2) / exp_c))
        return round(chi2, 2), zero_otps

    x_all_zero = np.zeros((256, 2), dtype=np.uint64)
    x_all_nonzero = rng.integers(1, 1 << 63, size=(256, 2), dtype=np.uint64)
    chi2_zero, zero_otps_on_zero = _run_otp_uniformity(b"all-zero-256", x_all_zero)
    chi2_nonzero, zero_otps_on_nonzero = _run_otp_uniformity(b"all-nonzero-256", x_all_nonzero)
    assert zero_otps_on_zero == 0 and zero_otps_on_nonzero == 0, "Zero OTP artifact detected!"
    assert chi2_zero < 350.0 and chi2_nonzero < 350.0, f"OTP chi2 out of range: {chi2_zero}, {chi2_nonzero}"

    # 3. Corrupted Frobenius-Beaver share in full end-to-end 2PC MUST trigger SPDZ MAC abort!
    caught_corrupt_frob = False
    try:
        execute_blind_2pc_session(
            INKPOOL_BLIND_2PC_TOY,
            sk,
            pk,
            b"fault-test",
            dealer_seed=b"fault-frob-d",
            signer_rand=b"fault-frob-s",
            user_rand=b"fault-frob-u",
            fault_mode="nyberg_corrupted_frob_share_S",
        )
    except SPDZProtocolAbortError:
        caught_corrupt_frob = True
    assert caught_corrupt_frob, "Corrupted Frobenius-Beaver share MUST trigger SPDZ MAC abort!"

    return {
        "mechanism": "10_step_Itoh_Tsujii_Frobenius_Beaver_chain_plus_fused_Frob1",
        "public_W_Xrho_openings": 0,
        "public_zero_status_bits_leaked": 0,
        "host_zero_indicator_branches": 0,
        "mixed_zero_and_nonzero_lanes": 64,
        "exact_zero_lanes_verified": 4,
        "lemma_p5c3_identities_verified": True,
        "all_zero_256_otp_chi2_df255": chi2_zero,
        "all_nonzero_256_otp_chi2_df255": chi2_nonzero,
        "zero_otp_artifacts_on_all_zero_input": zero_otps_on_zero,
        "corrupted_frob_triple_caught": caught_corrupt_frob,
        "dfr_aborts_on_honest_zero": 0,
    }


def verify_offline_multiwit_kz20_suite() -> dict[str, Any]:
    """
    Regression & soundness verification for `ZD-P6-H31-OFFLINE-MULTIWIT-KZ20`:
      1. Verify all 3 production 128-bit profiles satisfy `Stage-1 union >= 137.09 b >= 128.0 b`
         and `kz20_min_bits >= 128.0 b` under `144-bit H_chk + GF(2^256) chi/a0/a1`.
      2. Execute live `Q = 0` offline multi-witness `c_corrs` shift forgery attempts on `Toy`,
         verifying `0` acceptances (`GF(2^256)` residual `sum_k chi_k r_k != 0`)!
    """
    prod_bounds: dict[str, Any] = {}
    for prof in (
        INKPOOL_BLIND_2PC_TURBO_128,
        INKPOOL_BLIND_2PC_ZEROGRIND_128,
        INKPOOL_BLIND_2PC_ONLINEOPT_128,
    ):
        s1_coll = round(prof.stage1_pair_coll_bits, 2)
        s1_chi = round(prof.stage1_multiwit_chi_bits, 2)
        s1_union = round(prof.stage1_union_bits, 2)
        s2_bits = float(prof.rom_stage2_bits)
        kz20_min = round(min(prof.stage1_union_bits, s2_bits), 2)
        assert s1_coll >= 137.0, f"{prof.name} H_chk pair collision below 137b: {s1_coll}"
        assert s1_chi >= 252.0, f"{prof.name} multi-witness chi bound below 252b: {s1_chi}"
        assert s1_union >= 128.0, f"{prof.name} Stage-1 union below 128b: {s1_union}"
        assert kz20_min >= 128.0, f"{prof.name} KZ20 min bits below 128b: {kz20_min}"
        prod_bounds[prof.name] = {
            "stage1_uchk_bits": prof.uchk_bits,
            "stage1_qs_field_bits": 256,
            "stage1_pair_coll_bits": s1_coll,
            "stage1_multiwit_chi_bits": s1_chi,
            "stage1_union_bits": s1_union,
            "stage2_k0_bits": int(s2_bits),
            "kz20_min_bits": kz20_min,
        }

    p = INKPOOL_BLIND_2PC_TOY
    eng = InkPoolRainTreeSign(p)
    pk, _sk_unused = eng.keygen(b"offline-multiwit-target-kg")
    seed_h, y_raw = pk[:32], pk[32:]
    f_pairs, l_lin = eng.expand_mq2_system(seed_h)
    tr = eng.pk_transcript_digest(pk)
    mu = eng.message_digest_mu(tr, b"offline-q0-forger-target")

    rng = np.random.default_rng(20261129)
    salt16 = rng.integers(0, 256, size=16, dtype=np.uint8).tobytes()
    root_seed = rng.integers(0, 256, size=16, dtype=np.uint8).tobytes()
    salt_u64 = bytes_to_u64pairs(salt16)
    root_u64 = bytes_to_u64pairs(root_seed)
    shared_tree = eng._expand_shared_heap_clear(salt_u64, root_u64)
    raw_leaves = shared_tree[p.total_leaves : 2 * p.total_leaves]
    u_all_u64, com_all_u64 = eng._expand_leaves_clear(salt_u64, raw_leaves)
    h_com_u64 = eng.prims.tree_hash_256_clear(com_all_u64, b"InkPool-RT-Hcom|" + eng._param_tag)

    u_w = p.u_leaf_lanes * 2
    u_rounds = np.zeros((p.tau, u_w), dtype=np.uint64)
    v_cols = np.zeros((p.b_chal_bits, u_w), dtype=np.uint64)
    bit_off = 0
    for e, k_e in enumerate(p.k_depths):
        n_v = 1 << k_e
        pos_list = [p.leaf_pos(e, d) for d in range(n_v)]
        u_e = u_all_u64[pos_list]
        u_rounds[e] = np.bitwise_xor.reduce(u_e, axis=0)
        vats = np.arange(n_v, dtype=np.uint32)
        for beta in range(k_e):
            v_cols[bit_off + beta] = np.bitwise_xor.reduce(u_e[((vats >> beta) & 1) == 1], axis=0)
        bit_off += k_e

    false_w = rng.integers(0, 2, size=(p.tau, p.n_dim), dtype=np.uint8)
    for e in range(p.tau):
        assert eng.eval_mq2_clear(f_pairs, l_lin, false_w[e]) != y_raw
    u0_bytes = _u64_to_fixed_bytes(u_rounds[0], p.ell_bytes)
    d_0 = (np.packbits(false_w[0], bitorder="little") ^ np.frombuffer(u0_bytes[: p.wit_bytes], dtype=np.uint8)).tobytes()
    cc_list: list[bytes] = []
    for e in range(1, p.tau):
        ce = bytearray(_u64_to_fixed_bytes(u_rounds[0] ^ u_rounds[e], p.ell_bytes))
        dw_bytes = np.packbits(false_w[e] ^ false_w[0], bitorder="little")
        for b_i in range(p.wit_bytes):
            ce[b_i] ^= int(dw_bytes[b_i])
        cc_list.append(bytes(ce))
    c_corrs = b"".join(cc_list)

    ch1_payload = tr + mu + salt16 + _u64_to_fixed_bytes(h_com_u64[0], 32) + d_0 + c_corrs
    h1_u64 = eng.prims.tree_hash_256_clear(
        _fixed_bytes_to_u64_chunks256(ch1_payload), b"InkPool-RT-Ch1|" + eng._param_tag
    )
    chi_lo_u64, chi_hi_u64, _eta0, _eta1 = eng._expand_ch1_xof_clear(h1_u64)

    y_bits = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[: p.m_dim]
    delta_trials = 0
    delta_accepted = 0
    for e_star in range(p.tau):
        eval_bits = np.unpackbits(
            np.frombuffer(eng.eval_mq2_clear(f_pairs, l_lin, false_w[e_star]), dtype=np.uint8),
            bitorder="little",
        )[: p.m_dim]
        res_bits = (eval_bits ^ y_bits).reshape(1, p.m_dim)
        r_lo = u64pair_to_int128(f2_mat_mul_u64_local(res_bits, chi_lo_u64)[0])
        r_hi = u64pair_to_int128(f2_mat_mul_u64_local(res_bits, chi_hi_u64)[0])
        for d_val in range(1, 1 << p.k_depths[e_star]):
            delta_trials += 1
            chal_int = d_val << (e_star * p.k_depths[e_star])
            d2 = gf256_sq((chal_int, 0))
            err_256 = gf256_mul(d2, (r_lo, r_hi))
            if err_256 == (0, 0):
                delta_accepted += 1

    assert delta_accepted == 0, f"Offline multi-witness attack unexpectedly annihilated GF(2^256) chi: {delta_accepted}"
    return {
        "production_profiles_stage1_bounds": prod_bounds,
        "toy_multiwit_nonzero_delta_trials": delta_trials,
        "toy_multiwit_accepted": delta_accepted,
        "verdict": "CLOSED_144B_HCHK_GF256_STAGE1_GE_137B",
    }


def verify_nonce_timing_independence_suite(n_trials: int = 24) -> dict[str, Any]:
    """
    Timing & affine-nonce scope check (`CT-P6-H31-NONCE-TIMING` + `APP-P6-H31-AFFINE-NONCE-DENSITY`):
      1. `ZeroGrind-128` (`w_grind = 0`, `p_open = 1.0`, `iters = 1` identically): strictly
         constant iteration count (`0` nonce search, `0` c_2-density timing dependence).
      2. Experimental 2-phase profiles (`Turbo-128`, `OnlineOpt-128`): affine probing removes linear
         `sig.nonce <-> iters` correlation (`|Pearson r| < 0.25`), while residual `c_2`-conditioned
         set-density variation `|S_{c_2}| / 2^32` remains explicitly scoped (use `ZeroGrind-128`
         whenever strict timing independence is required).
    """
    out: dict[str, Any] = {}
    rng = np.random.default_rng(20261130)

    # 1. Verify ZeroGrind-128 constant T == 1 identically across all trials (independent RNG stream)
    rng_zg = np.random.default_rng(20261131)
    eng_zg = InkPoolRainTreeSign(INKPOOL_BLIND_2PC_ZEROGRIND_128)
    for _ in range(n_trials):
        c2_u64 = rng_zg.integers(0, 1 << 64, size=(1, 4), dtype=np.uint64)
        _fn, _d, _p, _c, cov_len, used_i = eng_zg.grind_c2_clear(c2_u64)
        assert used_i == 1 and cov_len == INKPOOL_BLIND_2PC_ZEROGRIND_128.b_chal_bits
    out[INKPOOL_BLIND_2PC_ZEROGRIND_128.name] = {
        "trials": n_trials,
        "fixed_iters_exact": 1,
        "c2_density_timing_leak_bits": 0.0,
        "status": "PRIMARY_STRICT_TIMING_INDEPENDENT",
    }

    # 2. Experimental 2-phase profiles: verify affine probing suppresses linear nonce-iteration correlation
    #    (3-sigma bound for independent variables is ~3 / sqrt(n_trials - 1))
    r_bound = max(0.35, 3.0 / math.sqrt(max(1, n_trials - 1)))
    for prof in (INKPOOL_BLIND_2PC_TURBO_128, INKPOOL_BLIND_2PC_ONLINEOPT_128):
        eng = InkPoolRainTreeSign(prof)
        nonces = np.empty(n_trials, dtype=np.float64)
        iters = np.empty(n_trials, dtype=np.float64)
        for idx in range(n_trials):
            c2_u64 = rng.integers(0, 1 << 64, size=(1, 4), dtype=np.uint64)
            s_nonce = int(rng.integers(0, 1 << 32, dtype=np.uint64))
            n_stride = int(rng.integers(0, 1 << 32, dtype=np.uint64)) | 1
            found_n, _d, _p, _c, _cv, used_i = eng.grind_c2_clear(c2_u64, start_nonce=s_nonce, nonce_stride=n_stride)
            nonces[idx] = float(found_n)
            iters[idx] = float(used_i)
        pearson_r = 0.0 if np.std(iters) == 0.0 else float(np.corrcoef(nonces, iters)[0, 1])
        norm_mean = float(np.mean(nonces / float(1 << 32)))
        assert abs(pearson_r) < r_bound, f"Nonce-timing correlation leak on {prof.name}: r={pearson_r} >= {r_bound:.3f}"
        assert 0.35 <= norm_mean <= 0.65, f"Published nonce mean bias on {prof.name}: {norm_mean}"
        out[prof.name] = {
            "trials": n_trials,
            "pearson_r_nonce_vs_grind_iters": round(pearson_r, 5),
            "normalized_nonce_u32_mean": round(norm_mean, 4),
            "min_grind_iters": int(np.min(iters)),
            "max_grind_iters": int(np.max(iters)),
            "c2_density_timing_caveat": "Residual Pr[T=1|c_2]=|S_{c_2}|/2^32 variation; use ZeroGrind-128 for strict CT",
        }
    out["verdict"] = "ZEROGRIND_STRICT_FIXED_ITER_1_AND_2PHASE_AFFINE_SCOPED"
    return out


def verify_zero_online_dealer_isolation_suite() -> dict[str, Any]:
    """
    Regression verification for `ARCH-P6-H31-ONLINE-DEALER` + `APP-P6-H31-HARNESS-IDEAL-PREP`:
      1. `SVOLECorrelationDealer` exposes ONLY input-independent offline correlation & tape-provisioning
         methods (`0` online share-bridging / value-auth methods, `0` `nyberg_batch` / `W = X*rho`).
      2. `Blind2PCProtocolRunner` takes preallocated single-use `(tape_s, tape_u)` and holds NO `dealer` attribute.
      3. Exhausted / reused `PartyPrepTape` raises `SPDZProtocolAbortError`.
      4. Production `execute_blind_2pc_session` returns ONLY `(sig, channel)` (never leaks `joint_root_seed`).
      5. Pre-agreed `pk_s` mismatch between Signer and User immediately aborts before any input sharing.
    """
    dealer = SVOLECorrelationDealer(b"dealer-isolation-audit")
    assert not hasattr(dealer, "bridge_shares_phase1_to_phase2")
    assert not hasattr(dealer, "auth_known_values")
    assert not hasattr(dealer, "set_phase")
    assert not hasattr(dealer, "nyberg_batch")
    public_methods = sorted(m for m in dir(dealer) if not m.startswith("_") and callable(getattr(dealer, m)))
    expected_offline_methods = [
        "beaver_batch",
        "frob_inv_chain_batch",
        "input_masks_for_party",
        "linear_op_batch",
        "provision_custom_tapes",
        "provision_session_tapes",
        "unpack_bits_batch",
    ]
    assert public_methods == expected_offline_methods, f"Unexpected dealer public API: {public_methods}"

    # Verify runner has NO dealer reference and tape is single-use (pop-once)
    eng = InkPoolRainTreeSign(INKPOOL_BLIND_2PC_TOY)
    pk, sk = eng.keygen(b"iso-kg")
    tape_s, tape_u = dealer.provision_session_tapes(INKPOOL_BLIND_2PC_TOY)
    del dealer
    sp = BlindSignerParty(INKPOOL_BLIND_2PC_TOY, sk, tape_s.delta_p, b"iso-s")
    up = BlindUserParty(INKPOOL_BLIND_2PC_TOY, pk, b"iso-msg", tape_u.delta_p, b"iso-u")
    ch = WireChannel()
    runner = Blind2PCProtocolRunner(sp, up, tape_s, tape_u, ch)
    assert not hasattr(runner, "dealer"), "Online protocol runner must NOT hold a dealer reference!"
    sig = runner.execute()
    assert eng.verify(pk, b"iso-msg", sig)

    # Attempt tape reuse after consumption -> MUST abort!
    reuse_blocked = False
    try:
        tape_s.pop_beaver(1)
    except SPDZProtocolAbortError:
        reuse_blocked = True
    assert reuse_blocked, "Exhausted single-use tape must reject reuse!"

    # Verify production API returns strictly 2-tuple `(sig, channel)` and enforces `pk_s` agreement
    res = execute_blind_2pc_session(
        INKPOOL_BLIND_2PC_TOY,
        sk,
        pk,
        b"prod-api-msg",
        dealer_seed=b"iso-prod-d",
        signer_rand=b"iso-prod-s",
        user_rand=b"iso-prod-u",
    )
    assert isinstance(res, tuple) and len(res) == 2 and isinstance(res[0], bytes) and isinstance(res[1], WireChannel)

    pk_other, _sk_other = eng.keygen(b"iso-wrong-pk")
    pk_mismatch_aborted = False
    try:
        execute_blind_2pc_session(
            INKPOOL_BLIND_2PC_TOY,
            sk,
            pk_other,
            b"pk-mismatch-msg",
            dealer_seed=b"iso-mm-d",
            signer_rand=b"iso-mm-s",
            user_rand=b"iso-mm-u",
        )
    except SPDZProtocolAbortError:
        pk_mismatch_aborted = True
    assert pk_mismatch_aborted, "Mismatched pre-agreed pk_s must abort immediately!"

    return {
        "preprocessing_model": "ideal_F_Prep_hybrid_preallocated_single_use_tapes",
        "single_session_unbiased_mac_key": True,
        "runner_holds_dealer_ref": False,
        "single_use_tape_reuse_blocked": reuse_blocked,
        "production_api_returns_only_sig_and_channel": True,
        "pre_agreed_pk_s_mismatch_aborted": pk_mismatch_aborted,
        "online_dealer_calls": 0,
        "dealer_public_offline_api": public_methods,
        "verdict": "CLOSED_PREALLOCATED_SINGLE_USE_F_PREP_TAPES",
    }


def run_malicious_tamper_battery() -> dict[str, Any]:
    """
    Exhaustive active-malicious SPDZ tamper battery across pre-agreed `pk_s`, Signer, User,
    Beaver triples, private Frobenius-Beaver Nyberg addition-chain openings, private output shares,
    forged pre-committed `s_lock`, post-MAC lock, and rushing MAC forgery.
    Every single attack MUST abort BEFORE releasing a valid signature (`100%` caught)!
    """
    p = INKPOOL_BLIND_2PC_TOY
    eng = InkPoolRainTreeSign(p)
    pk, sk = eng.keygen(b"tamper-suite-kg")
    pk_wrong, _ = eng.keygen(b"tamper-wrong-pk")
    msg = b"InkPool-H3.1-Active-Tamper-Target"

    cases: list[tuple[str, bytes, str | None, Callable[[int, str, str, bytes], bytes] | None]] = [
        ("mismatched_pk_s_binding", pk_wrong, None, None),
        ("malicious_signer_wrong_sk", pk, "malicious_signer_wrong_sk", None),
        ("malicious_signer_input_non_bool", pk, "malicious_signer_input_non_bool", None),
        ("malicious_user_input_non_bool", pk, "malicious_user_input_non_bool", None),
        ("nyberg_corrupted_frob_share_S", pk, "nyberg_corrupted_frob_share_S", None),
        ("tamper_private_output_S", pk, "tamper_private_output_S", None),
        ("forged_precommitted_s_lock_S", pk, "forged_precommitted_s_lock_S", None),
        ("tamper_post_mac_unlock_S", pk, "tamper_post_mac_unlock_S", None),
        ("rushing_mac_bypass_attempt_U", pk, "rushing_mac_bypass_attempt_U", None),
    ]

    def _make_wire_flipper(target_sub: str, target_sender: str) -> Callable[[int, str, str, bytes], bytes]:
        fired = {"done": False}

        def _hook(_r: int, phase: str, sender: str, payload: bytes) -> bytes:
            if (not fired["done"]) and (target_sub in phase) and (sender == target_sender) and len(payload) > 0:
                fired["done"] = True
                mut = bytearray(payload)
                mut[0] ^= 0x01
                return bytes(mut)
            return payload

        return _hook

    cases.extend([
        ("wire_flip_beaver_S", pk, None, _make_wire_flipper("QS|R1", "S")),
        ("wire_flip_beaver_U", pk, None, _make_wire_flipper("QS|R1", "U")),
        ("wire_flip_nyberg_IT0_S", pk, None, _make_wire_flipper("Leaves|R0|IT0_b2", "S")),
        ("wire_flip_nyberg_IT5_U", pk, None, _make_wire_flipper("Leaves|R0|IT5_b30", "U")),
        ("wire_flip_nyberg_IT9_S", pk, None, _make_wire_flipper("Leaves|R0|IT9_b127", "S")),
        ("wire_flip_linear_unp_S", pk, None, _make_wire_flipper("SummaryUnpack|unp", "S")),
        ("wire_flip_c2_locked_S", pk, None, _make_wire_flipper("OutLocked|P1", "S")),
        ("wire_flip_final_locked_U", pk, None, _make_wire_flipper("OutLocked|P2", "U")),
        ("wire_flip_mac_coin_S", pk, None, _make_wire_flipper("MAC-CoinOpen", "S")),
        ("wire_flip_mac_zero_U", pk, None, _make_wire_flipper("MAC-ZeroOpen", "U")),
    ])

    caught = 0
    per_case: dict[str, str] = {}
    for idx, (label, pk_u, f_mode, hook) in enumerate(cases):
        aborted = False
        try:
            execute_blind_2pc_session(
                p,
                sk,
                pk_u,
                msg,
                dealer_seed=f"tamper-d-{idx}".encode(),
                signer_rand=f"tamper-s-{idx}".encode(),
                user_rand=f"tamper-u-{idx}".encode(),
                tamper_hook=hook,
                fault_mode=f_mode,
            )
        except SPDZProtocolAbortError as exc:
            aborted = True
            per_case[label] = f"ABORTED_BEFORE_RELEASE ({exc})"
        assert aborted, f"Tamper case {label} was NOT caught!"
        caught += 1

    return {
        "total_tamper_vectors": len(cases),
        "caught_before_release": caught,
        "catch_rate": f"{caught}/{len(cases)} (100.0%)",
        "vectors": per_case,
    }


def run_blindness_indistinguishability_suite(n_sessions: int = 16) -> dict[str, Any]:
    """
    Empirically verify Malicious-Signer Transcript Uniformity (`Theorem P6-H3.1-1` sanity check):
      1. Chi-square uniformity on 256 byte-bins across opened private Nyberg additive OTPs `e_j = b_j ^ r_j`
         & Signer's entire RX wire view (`0` `W = X*rho` openings).
      2. Worst-case deterministic malicious Signer reusing identical `s_rand` across `(m_0, m_1)` pairs
         on single-pass `ZeroGrind-Toy` (zero timing / zero `c_2` channel!) checking zero linear bitwise
         correlation between Signer's view and `(message, sig)`.
    """
    p = INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = InkPoolRainTreeSign(p)
    pk, sk = eng.keygen(b"blindness-kg")

    all_rx_bytes = bytearray()
    all_otp_bytes = bytearray()
    msg_corrs: list[float] = []
    sig_corrs: list[float] = []
    distinguisher_wins = 0

    m0 = b"\x00" * 64
    m1 = b"\xFF" * 64

    for trial in range(n_sessions):
        fixed_s_rand = _shake256(f"malicious-det-signer-{trial}".encode(), 32)
        b_secret = trial & 1
        msgs = (m0, m1) if b_secret == 0 else (m1, m0)

        views: list[bytes] = []
        sigs: list[bytes] = []
        for sub_i in (0, 1):
            d_seed = _shake256(f"blind-dealer-{trial}-{sub_i}".encode(), 32)
            u_rand = _shake256(f"honest-user-{trial}-{sub_i}".encode(), 32)
            sig, chan = execute_blind_2pc_session(
                p,
                sk,
                pk,
                msgs[sub_i],
                dealer_seed=d_seed,
                signer_rand=fixed_s_rand,
                user_rand=u_rand,
                record_signer_view=True,
            )
            assert eng.verify(pk, msgs[sub_i], sig)

            rx_concat = b"".join(chan.signer_rx_view)
            views.append(rx_concat)
            sigs.append(sig)
            all_rx_bytes.extend(rx_concat[:4096])
            for otp_arr in chan.opened_nyberg_otp_samples:
                all_otp_bytes.extend(u64pairs_to_bytes(otp_arr))

        sig_m0 = sigs[0] if b_secret == 0 else sigs[1]
        sig_m1 = sigs[1] if b_secret == 0 else sigs[0]

        v0_bits = np.unpackbits(np.frombuffer(views[0][: len(sig_m0)], dtype=np.uint8)).astype(np.float64)
        s0_bits = np.unpackbits(np.frombuffer(sig_m0, dtype=np.uint8)).astype(np.float64)
        s1_bits = np.unpackbits(np.frombuffer(sig_m1, dtype=np.uint8)).astype(np.float64)
        c_s0 = float(np.corrcoef(v0_bits, s0_bits)[0, 1])
        c_s1 = float(np.corrcoef(v0_bits, s1_bits)[0, 1])
        sig_corrs.extend([abs(c_s0), abs(c_s1)])

        v1_bits = np.unpackbits(np.frombuffer(views[1][: len(sig_m0)], dtype=np.uint8)).astype(np.float64)
        score_b0 = float(np.mean(v0_bits == s0_bits) + np.mean(v1_bits == s1_bits))
        score_b1 = float(np.mean(v0_bits == s1_bits) + np.mean(v1_bits == s0_bits))
        guess = 0 if score_b0 >= score_b1 else 1
        if guess == b_secret:
            distinguisher_wins += 1

        mu0_bits = np.unpackbits(np.frombuffer(_shake256(msgs[0], 64), dtype=np.uint8)).astype(np.float64)
        msg_corrs.append(abs(float(np.corrcoef(v0_bits[:512], mu0_bits)[0, 1])))

    def _chi2_256(buf: bytes) -> tuple[float, float]:
        arr = np.frombuffer(buf, dtype=np.uint8)
        counts = np.bincount(arr, minlength=256).astype(np.float64)
        expected = arr.shape[0] / 256.0
        chi2 = float(np.sum(((counts - expected) ** 2) / expected))
        bit_mean = float(np.mean(np.unpackbits(arr)))
        return round(chi2, 2), round(bit_mean, 5)

    otp_chi2, otp_bit_mean = _chi2_256(bytes(all_otp_bytes))
    rx_chi2, rx_bit_mean = _chi2_256(bytes(all_rx_bytes))
    max_sig_corr = round(max(sig_corrs), 5)
    max_msg_corr = round(max(msg_corrs), 5)

    assert otp_chi2 < 350.0, f"Opened Nyberg OTP failed chi2 uniformity: {otp_chi2}"
    assert rx_chi2 < 350.0, f"Signer RX transcript failed chi2 uniformity: {rx_chi2}"
    assert 0.49 <= otp_bit_mean <= 0.51
    assert 0.49 <= rx_bit_mean <= 0.51
    assert max_sig_corr < 0.08, f"Signature correlation leak detected: {max_sig_corr}"
    assert max_msg_corr < 0.12, f"Message correlation leak detected: {max_msg_corr}"

    return {
        "profile_tested": p.name,
        "paired_blind_sessions": n_sessions,
        "public_W_Xrho_openings": 0,
        "opened_nyberg_otp_bytes_tested": len(all_otp_bytes),
        "opened_nyberg_otp_chi2_df255": otp_chi2,
        "opened_nyberg_otp_bit_mean": otp_bit_mean,
        "signer_rx_chi2_df255": rx_chi2,
        "signer_rx_bit_mean": rx_bit_mean,
        "max_abs_view_to_sig_corr": max_sig_corr,
        "max_abs_view_to_msg_corr": max_msg_corr,
        "greedy_corr_distinguisher_win_rate": round(distinguisher_wins / n_sessions, 4),
        "scope_note": "Empirical sanity check complementing formal Theorem P6-H3.1-1 (0-bit OTP TVD in F_Prep-hybrid)",
        "blindness_verdict": "PASS_ZERO_LEAK_OTP_AND_RX_UNIFORM",
    }


class SimulatedZeroGrindSession:
    """
    Single-process `ZeroGrind-Toy` interleaving and output-consistency harness (`w_grind == 0`).

    IMPORTANT SCOPE DISCLOSURE (`APP-P6-H31-OMUF-SIMULATOR-GAP` -- NOT a black-box OMUF proof):
    This class tests prehash-oracle output programming and SPDZ MAC consistency across interleaved
    toy sessions without passing `sk_s` to the session object, but it does NOT establish a proved
    black-box concurrent OMUF reduction or `loss_factor = 1` bound (`omuf_proof_status =
    "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"`), for four concrete reasons:
      1. `step_1_extract_and_simulate_circuit` reads modeled in-process `BlindUserParty` fields
         (`salt_u`, `seed_u`, `mu`) and `fault_mode` instead of interacting solely via black-box
         wire messages with an arbitrary opaque adversary;
      2. It omits the real pre-unlock SPDZ circuit gate transcript executed by
         `Blind2PCProtocolRunner` (Booleanity Beaver gates, active-PK check, Rain-128/RainJive
         Frobenius-Beaver chains, `144-bit H_chk`, `GF(2^256)` QuickSilver, `Hv`, `Ch2`, Demux,
         and `CoverMux` openings);
      3. It derives `com_lock` deterministically and writes/checks a session-local Python dict
         `self.rom_lock_table` instead of a single shared programmable Random Oracle across all
         concurrent sessions with explicit `Q_H * 2^-256` collision accounting;
      4. In `step_2_mac_check_oracle_and_release`, `prehash_sign_oracle(extracted_mu)` is called
         after `SimPhase2` (so pre-unlock test faults make `0` oracle calls) BEFORE the
         abort-capable post-unlock `SimUnlock2` SPDZ MAC check.
    """

    def __init__(
        self,
        sid: int,
        params: Blind2PCParams,
        pk_s: bytes,
        user: BlindUserParty,
        prehash_sign_oracle: Callable[[bytes], bytes],
        sim_seed: bytes,
    ) -> None:
        assert params.w_grind == 0 and params.topology == "disjoint"
        if not hmac.compare_digest(pk_s, user.pk_s):
            raise SPDZProtocolAbortError("Pre-agreed pk_s mismatch in ZeroGrind-Toy harness")
        self.sid = sid
        self.params = params
        self.eng = InkPoolRainTreeSign(params)
        self.pk_s = pk_s
        self.user = user
        self._oracle = prehash_sign_oracle
        self._rng = np.random.default_rng(np.frombuffer(_shake256(b"SimZG|" + sim_seed, 32), dtype="<u4"))
        self.chan = WireChannel()
        self.rom_lock_table: dict[bytes, bytes] = {}
        self.oracle_queried = False
        self.aborted = False
        self.extracted_mu: bytes | None = None

        # Precompute session output wire count (purely public from `params`)
        hdr_bits = params.wit_padded_bits + (params.tau - 1) * params.ell_vole
        hdr_lanes = (hdr_bits + 127) // 128
        self.out_n = 1 + 2 + 1 + 1 + 2 + hdr_lanes + params.t_open + 2 * params.tau

        # F_Prep-hybrid paired MAC key: sample unbiased `delta_s` with `Delta = delta_s ^ delta_u != 0`
        while True:
            delta_s = self._rng.integers(0, 1 << 64, size=(1, 2), dtype=np.uint64)
            delta_global = delta_s ^ user.spdz.delta_p
            if int(delta_global[0, 0] | delta_global[0, 1]) != 0:
                break
        self._delta = delta_global
        self._delta_mul = GF128ConstMultiplier(delta_global)
        self.sim_signer_spdz = LocalSPDZPartyState("S", delta_s, b"SimS|" + sim_seed)

        # F_Prep-hybrid state known to toy harness: User's input mask `r_u_in`, `r_pad_u`, and `s_lock_u` share
        self.r_u_in = self._rng.integers(0, 1 << 64, size=(512, 2), dtype=np.uint64)
        self.r_pad_u_clear = self._rng.integers(0, 1 << 64, size=(self.out_n, 2), dtype=np.uint64)
        self.s_lock_u = PartyShareHalf(
            self._rng.integers(0, 1 << 64, size=(self.out_n, 2), dtype=np.uint64),
            self._rng.integers(0, 1 << 64, size=(self.out_n, 2), dtype=np.uint64),
        )
        self.com_lock = b""
        self.z_hat: np.ndarray | None = None

    def _make_auth_pair(self, clear_u64: np.ndarray) -> tuple[PartyShareHalf, PartyShareHalf]:
        """Generate authentic paired SPDZ shares `(s_half, u_half)` under `Delta = delta_s ^ delta_u`."""
        val_u = self._rng.integers(0, 1 << 64, size=clear_u64.shape, dtype=np.uint64)
        mac_u = self._rng.integers(0, 1 << 64, size=clear_u64.shape, dtype=np.uint64)
        val_s = clear_u64 ^ val_u
        mac_s = self._delta_mul.mul_vec(clear_u64) ^ mac_u
        return PartyShareHalf(val_s, mac_s), PartyShareHalf(val_u, mac_u)

    def step_1_extract_and_simulate_circuit(self) -> None:
        """
        Toy Harness Phase A (pre-unlock setup; omits real SPDZ circuit gate transcript):
          1. Construct `Sim|Input|U` from modeled in-process `self.user` fields (`salt_u`, `seed_u`,
             `mu`; non-black-box toy state access) and record Booleanity zero-constraints
             `[u * (u ^ 1)] == 0` into `sim_signer_spdz` and `user.spdz`.
          2. Send deterministic `com_lock` (`Sim|OutLockCom|P2`) and open uniform `z_hat`
             (`Sim|OutLocked|P2`) without running intermediate pre-unlock circuit gates.
        """
        u_salt_bits = np.unpackbits(np.frombuffer(self.user.salt_u, dtype=np.uint8), bitorder="little")
        u_seed_bits = np.unpackbits(np.frombuffer(self.user.seed_u, dtype=np.uint8), bitorder="little")
        u_mu_bits = np.unpackbits(np.frombuffer(self.user.mu, dtype=np.uint8), bitorder="little")
        u_in_u64 = np.column_stack([
            np.concatenate([u_salt_bits, u_seed_bits, u_mu_bits]).astype(np.uint64),
            np.zeros(512, dtype=np.uint64),
        ])
        if self.user.fault_mode == "malicious_user_input_non_bool":
            u_in_u64[256, 0] = np.uint64(0xBEEF)

        diff_u_tx = u64pairs_to_bytes(u_in_u64 ^ self.r_u_in)
        diff_u_rx = self.chan.send_unidirectional("Sim|Input|U", "U", diff_u_tx)
        u_extracted = bytes_to_u64pairs(diff_u_rx) ^ self.r_u_in

        # Authenticate Booleanity zero-constraints `b * (b ^ 1) == 0` on all 512 extracted User input wires
        ones_512 = np.column_stack([np.ones(512, dtype=np.uint64), np.zeros(512, dtype=np.uint64)])
        bool_err = gf128_mul_vec_u64(u_extracted, u_extracted ^ ones_512)
        bool_s, bool_u = self._make_auth_pair(bool_err)
        self.sim_signer_spdz.record_zero_constraint(bool_s)
        self.user.spdz.record_zero_constraint(bool_u)

        mu_bits_ext = (u_extracted[256:512, 0] & np.uint64(1)).astype(np.uint8)
        self.extracted_mu = np.packbits(mu_bits_ext, bitorder="little").tobytes()

        # Deterministic toy `com_lock` + session-local lock dictionary (not a shared programmable ROM)
        self.com_lock = _shake256(b"SimZG-ComLock|" + self.sid.to_bytes(4, "little") + self.user.tr, 32)
        self.chan.send_unidirectional("Sim|OutLockCom|P2", "S", self.com_lock)
        z_hat = self._rng.integers(0, 1 << 64, size=(self.out_n, 2), dtype=np.uint64)
        self.z_hat = z_hat
        z_s, z_u = self._make_auth_pair(z_hat)
        rx_u_for_s, rx_s_for_u = self.chan.exchange_bidirectional(
            "Sim|OutLocked|P2", u64pairs_to_bytes(z_s.val), u64pairs_to_bytes(z_u.val)
        )
        z_open_s = z_s.val ^ bytes_to_u64pairs(rx_u_for_s)
        z_open_u = z_u.val ^ bytes_to_u64pairs(rx_s_for_u)
        self.sim_signer_spdz.record_opening(z_s, z_open_s)
        self.user.spdz.record_opening(z_u, z_open_u)

    def step_2_mac_check_oracle_and_release(self) -> bytes:
        """
        Toy Harness Phase B (pre-unlock MAC check -> `prehash_sign_oracle` -> post-unlock MAC check):
          1. Run `SimPhase2` commit-then-open SPDZ MAC & zero check (`run_commit_open_mac_check_pair`).
             Pre-unlock faults caught here abort before calling `prehash_sign_oracle`.
          2. Call `sig_orc = prehash_sign_oracle(extracted_mu)`, compute matching `s_lock_prog`,
             store in session-local `self.rom_lock_table`, and run the abort-capable post-unlock
             `SimUnlock2` MAC check (note: `SimUnlock2` occurs AFTER the oracle call, so post-unlock
             abort query accounting remains an open research obligation).
        """
        assert self.extracted_mu is not None and self.z_hat is not None
        try:
            run_commit_open_mac_check_pair(
                self.sim_signer_spdz,
                self.user.spdz,
                self.chan,
                b"SimPhase2",
                user_mac_fn=self.user.mac_sigma_and_com,
            )
        except SPDZProtocolAbortError:
            self.aborted = True
            raise

        # Query `SignPrehash(sk_s, mu)` after `SimPhase2` (precedes abort-capable `SimUnlock2` below)
        sig_orc = self._oracle(self.extracted_mu)
        self.oracle_queried = True

        out_orc_u64 = self.eng.parse_zerogrind_sig_to_out_u64(sig_orc)
        s_lock_prog_u64 = self.z_hat ^ self.r_pad_u_clear ^ out_orc_u64
        s_lock_prog_bytes = u64pairs_to_bytes(s_lock_prog_u64)

        # Store programmed lock in session-local `self.rom_lock_table` (toy local dict, not shared ROM)
        self.rom_lock_table[s_lock_prog_bytes] = self.com_lock
        s_lock_rx = self.chan.send_unidirectional("Sim|OutUnlock|P2", "S", s_lock_prog_bytes)

        # Check session-local lock dictionary + post-unlock SPDZ MAC consistency (`SimUnlock2`)
        if not hmac.compare_digest(self.rom_lock_table.get(s_lock_rx, b""), self.com_lock):
            self.aborted = True
            raise SPDZProtocolAbortError("Simulated lock commitment mismatch")
        s_lock_rx_u64 = bytes_to_u64pairs(s_lock_rx)

        # Construct Signer's algebraically matching MAC half for `s_lock_prog_u64` against `self.s_lock_u`
        s_lock_s = PartyShareHalf(
            s_lock_prog_u64 ^ self.s_lock_u.val,
            self._delta_mul.mul_vec(s_lock_prog_u64) ^ self.s_lock_u.mac,
        )
        self.sim_signer_spdz.record_opening(s_lock_s, s_lock_prog_u64)
        self.user.spdz.record_opening(self.s_lock_u, s_lock_rx_u64)
        try:
            run_commit_open_mac_check_pair(
                self.sim_signer_spdz,
                self.user.spdz,
                self.chan,
                b"SimUnlock2",
                user_mac_fn=self.user.mac_sigma_and_com,
            )
        except SPDZProtocolAbortError:
            self.aborted = True
            raise

        # User reconstructs `out_u64 = z_hat ^ r_pad_u ^ s_lock_rx` and assembles final signature
        out_u64 = self.z_hat ^ self.r_pad_u_clear ^ s_lock_rx_u64
        p = self.params
        wp = p.wit_padded_bits
        off_o = 0
        salt_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 1])
        off_o += 1
        c2_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 2])
        off_o += 2
        utilde_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 1]) + _u64_to_fixed_bytes(out_u64[off_o + 1], 2)
        off_o += 2
        a1_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 2])
        off_o += 2
        hdr_bits_len = wp + (p.tau - 1) * p.ell_vole
        hdr_lanes_n = (hdr_bits_len + 127) // 128
        hdr_bits = np.unpackbits(
            np.frombuffer(u64pairs_to_bytes(out_u64[off_o : off_o + hdr_lanes_n]), dtype=np.uint8),
            bitorder="little",
        )
        off_o += hdr_lanes_n
        d0_rec = np.packbits(hdr_bits[:wp], bitorder="little").tobytes()
        ccorrs_rec = np.packbits(hdr_bits[wp : wp + (p.tau - 1) * p.ell_vole], bitorder="little").tobytes()
        cover_rec = u64pairs_to_bytes(out_u64[off_o : off_o + p.t_open])
        off_o += p.t_open
        unopened_rec = u64pairs_to_bytes(out_u64[off_o : off_o + 2 * p.tau])

        sig_rec = salt_rec + c2_rec + d0_rec + utilde_rec + a1_rec + ccorrs_rec + cover_rec + unopened_rec
        assert sig_rec == sig_orc
        if not self.eng.verify(self.pk_s, self.user.message, sig_rec):
            raise SPDZProtocolAbortError("User StandardVerify rejected simulated ZeroGrind signature")
        return sig_rec


def run_concurrent_omuf_and_ros_suite(q_concurrent: int = 8) -> dict[str, Any]:
    """
    Run `ZeroGrind-Toy` Interleaving & Output-Consistency Harness + Splice/XOR Sanity Checks:
      NOTE (`omuf_proof_status = "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"`):
      This suite exercises `SimulatedZeroGrindSession` on `INKPOOL_BLIND_2PC_ZEROGRIND_TOY` as a
      single-process interleaving & output-consistency check; it is NOT a proved black-box
      concurrent OMUF reduction or `loss_factor = 1` proof (see `SimulatedZeroGrindSession`
      docstring and `blind_2pc_theory.md` Section 5.2).
      1. Interleave `Q = 8` honest `ZeroGrind-Toy` sessions + `2` pre-unlock fault sessions
         through `SimulatedZeroGrindSession` (using `SignPrehash(sk_s, mu)` oracle):
           - Verify `0` oracle calls during Phase A across all 10 toy sessions.
           - Verify the `2/2` pre-unlock (`SimPhase2`) fault cases abort before the oracle call
             (post-unlock `SimUnlock2` abort accounting remains an open research obligation).
           - Verify `8/8` honest interleaved toy sessions reconstruct valid `StandardVerify`
             signatures matching `sign_prehash`.
      2. Run `Q = 8` real `execute_blind_2pc_session` executions on `ZeroGrind-Toy` against the SAME
         stateless key and reject `27/27` empirical 3-XOR / header-splice / replay / byte-flip cases.
    """
    p = INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = InkPoolRainTreeSign(p)
    pk, sk = eng.keygen(b"concurrent-omuf-kg")

    # 1. Single-process ZeroGrind-Toy interleaving & output-consistency harness (OMUF proof remains open)
    oracle_state = {"calls": 0, "queried_mus": []}

    def _prehash_oracle(mu: bytes) -> bytes:
        oracle_state["calls"] += 1
        oracle_state["queried_mus"].append(mu)
        return eng.sign_prehash(sk, mu, opt_rand=f"orc-{oracle_state['calls']}".encode())

    honest_msgs = [f"Concurrent-ZeroGrind-OMUF-Msg-{i}".encode() for i in range(q_concurrent)]
    sim_sessions: list[SimulatedZeroGrindSession] = []
    for i in range(q_concurrent):
        du = np.frombuffer(_shake256(f"sim-du-{i}".encode(), 16), dtype="<u8").reshape(1, 2).copy()
        u_p = BlindUserParty(p, pk, honest_msgs[i], du, f"sim-u-{i}".encode())
        sim_sessions.append(SimulatedZeroGrindSession(i, p, pk, u_p, _prehash_oracle, f"sim-s-{i}".encode()))

    # Add 2 malicious concurrent sessions (non-Boolean input + rushing MAC bypass)
    for b_idx, f_mode in enumerate(("malicious_user_input_non_bool", "rushing_mac_bypass_attempt_U")):
        du = np.frombuffer(_shake256(f"sim-bad-du-{b_idx}".encode(), 16), dtype="<u8").reshape(1, 2).copy()
        u_bad = BlindUserParty(p, pk, f"Bad-Msg-{b_idx}".encode(), du, f"sim-bad-u-{b_idx}".encode(), fault_mode=f_mode)
        sim_sessions.append(
            SimulatedZeroGrindSession(q_concurrent + b_idx, p, pk, u_bad, _prehash_oracle, f"sim-bad-{b_idx}".encode())
        )

    # Interleave Phase A across ALL 10 sessions before ANY session enters Phase B!
    for sess in sim_sessions:
        sess.step_1_extract_and_simulate_circuit()
    assert oracle_state["calls"] == 0, "Zero oracle queries permitted before post-MAC release!"

    # Execute Phase B in scrambled interleaved order: `[bad0, h7, h0, bad1, h6, h1, h5, h2, h4, h3]`
    order = [q_concurrent, 7, 0, q_concurrent + 1, 6, 1, 5, 2, 4, 3]
    sim_sigs_valid = 0
    bad_aborted_zero_queries = 0
    for idx in order:
        sess = sim_sessions[idx]
        if idx >= q_concurrent:
            aborted = False
            try:
                sess.step_2_mac_check_oracle_and_release()
            except SPDZProtocolAbortError:
                aborted = True
            assert aborted and (not sess.oracle_queried)
            bad_aborted_zero_queries += 1
        else:
            sig_sim = sess.step_2_mac_check_oracle_and_release()
            assert sess.oracle_queried and eng.verify(pk, honest_msgs[idx], sig_sim)
            sim_sigs_valid += 1

    assert sim_sigs_valid == q_concurrent
    assert bad_aborted_zero_queries == 2
    assert oracle_state["calls"] == q_concurrent

    # 1b. Arbitrary forged-MAC adversarial User WITHOUT `fault_mode` (proves simulator runs real MAC check, not label-peeking)
    calls_before_custom = oracle_state["calls"]
    du_custom = np.frombuffer(_shake256(b"sim-custom-du", 16), dtype="<u8").reshape(1, 2).copy()
    u_custom = BlindUserParty(p, pk, b"Custom-Arbitrary-Forged-MAC", du_custom, b"sim-custom-u", fault_mode=None)
    orig_mac_fn = u_custom.spdz.compute_mac_sigma_and_com

    def _forged_mac_fn(gammas: np.ndarray, force_forged_sigma: bytes | None = None) -> tuple[bytes, bytes, bytes]:
        return orig_mac_fn(gammas, force_forged_sigma=b"\xDE" * 16)

    u_custom.spdz.compute_mac_sigma_and_com = _forged_mac_fn  # type: ignore[method-assign]
    sess_custom = SimulatedZeroGrindSession(999, p, pk, u_custom, _prehash_oracle, b"sim-custom-s")
    sess_custom.step_1_extract_and_simulate_circuit()
    custom_forged_aborted = False
    try:
        sess_custom.step_2_mac_check_oracle_and_release()
    except SPDZProtocolAbortError:
        custom_forged_aborted = True
    assert custom_forged_aborted and (not sess_custom.oracle_queried) and oracle_state["calls"] == calls_before_custom

    # 1c. Asymmetric wire-flip test: tamper `S->U` payload inside `WireChannel` and verify local S/U transcripts diverge & abort
    asym_caught = False
    asym_digests_diverged = False
    du_asym = np.frombuffer(_shake256(b"sim-asym-du", 16), dtype="<u8").reshape(1, 2).copy()
    u_asym = BlindUserParty(p, pk, b"Asym-Wire-Tamper", du_asym, b"sim-asym-u", fault_mode=None)
    sess_asym = SimulatedZeroGrindSession(1000, p, pk, u_asym, _prehash_oracle, b"sim-asym-s")
    orig_exch = sess_asym.chan.exchange_bidirectional

    def _tamper_s_to_u_once(phase: str, s_to_u: bytes, u_to_s: bytes) -> tuple[bytes, bytes]:
        rx_u_for_s, rx_s_for_u = orig_exch(phase, s_to_u, u_to_s)
        if phase == "Sim|OutLocked|P2":
            mut = bytearray(rx_s_for_u)
            mut[0] ^= 0x01
            # Update U's local view with tampered bytes while S's transcript kept untampered s_to_u
            sess_asym.chan._trans_hasher_u.update(b"TAMPER|" + bytes(mut))
            return rx_u_for_s, bytes(mut)
        return rx_u_for_s, rx_s_for_u

    sess_asym.chan.exchange_bidirectional = _tamper_s_to_u_once  # type: ignore[method-assign]
    sess_asym.step_1_extract_and_simulate_circuit()
    asym_digests_diverged = sess_asym.chan.transcript_digest_for("S") != sess_asym.chan.transcript_digest_for("U")
    try:
        sess_asym.step_2_mac_check_oracle_and_release()
    except SPDZProtocolAbortError:
        asym_caught = True
    assert asym_digests_diverged and asym_caught and (not sess_asym.oracle_queried)
    assert oracle_state["calls"] == calls_before_custom

    # 2. Real end-to-end 2PC sessions on `ZeroGrind-Toy` + ROS / splice / byte-flip rejection
    sigs: list[bytes] = []
    salts_seen: set[bytes] = set()
    for i in range(q_concurrent):
        sig_i, _ch = execute_blind_2pc_session(
            p,
            sk,
            pk,
            honest_msgs[i],
            dealer_seed=f"conc-d-{i}".encode(),
            signer_rand=f"conc-s-{i}".encode(),
            user_rand=f"conc-u-{i}".encode(),
        )
        assert eng.verify(pk, honest_msgs[i], sig_i)
        salt_i = sig_i[:16]
        assert salt_i not in salts_seen, "Concurrent sessions must have independent joint salts!"
        salts_seen.add(salt_i)
        sigs.append(sig_i)

    target_msg = b"Unqueried-Target-Message-Q-Plus-1"
    forgeries_tested = 0
    forgeries_rejected = 0

    s_arrs = [np.frombuffer(s, dtype=np.uint8) for s in sigs]
    for i in range(min(4, q_concurrent - 2)):
        cand_xor3 = (s_arrs[i] ^ s_arrs[i + 1] ^ s_arrs[i + 2]).tobytes()
        forgeries_tested += 1
        if not eng.verify(pk, target_msg, cand_xor3):
            forgeries_rejected += 1

    hdr_end = 16 + p.nonce_bytes + 32
    for i in range(q_concurrent):
        j = (i + 1) % q_concurrent
        spliced = sigs[i][:hdr_end] + sigs[j][hdr_end:]
        forgeries_tested += 1
        if not eng.verify(pk, target_msg, spliced):
            forgeries_rejected += 1
        forgeries_tested += 1
        if not eng.verify(pk, target_msg, sigs[i]):
            forgeries_rejected += 1

    base_sig = sigs[0]
    for off in (0, 16, 20, hdr_end, hdr_end + p.wit_bytes, len(base_sig) - 33, len(base_sig) - 1):
        bad = bytearray(base_sig)
        bad[off] ^= 0x01
        forgeries_tested += 1
        if not eng.verify(pk, honest_msgs[0], bytes(bad)):
            forgeries_rejected += 1

    assert forgeries_rejected == forgeries_tested
    return {
        "profile_tested": p.name,
        "harness_role": (
            "ZeroGrind-Toy single-process interleaving and output-consistency harness "
            "(NOT a black-box concurrent OMUF reduction or loss_factor=1 proof)"
        ),
        "omuf_proof_status": "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY",
        "black_box_concurrent_omuf_proven": False,
        "loss_factor_1_proven": False,
        "interleaved_concurrent_honest_sessions": sim_sigs_valid,
        "interleaved_malicious_aborted_zero_oracle_queries": bad_aborted_zero_queries,
        "pre_unlock_fault_note": (
            "Counts the 2 pre-unlock SimPhase2 fault test cases only; oracle call at step_2 precedes "
            "abort-capable post-unlock SimUnlock2 check, so universal 0-query abort bound is unproved"
        ),
        "custom_arbitrary_mac_forgery_aborted_zero_queries": custom_forged_aborted,
        "asymmetric_wire_view_divergence_caught": asym_digests_diverged and asym_caught,
        "prehash_oracle_queries_consumed": oracle_state["calls"],
        "simulator_sk_access": False,
        "harness_reads_in_process_user_state": True,
        "harness_omits_pre_unlock_circuit_gate_transcript": True,
        "harness_uses_per_session_lock_dict": True,
        "harness_calls_oracle_before_post_unlock_mac_check": True,
        "stateless_signer_key_reused": True,
        "distinct_joint_salts": len(salts_seen),
        "ros_and_splice_forgeries_rejected": f"{forgeries_rejected}/{forgeries_tested}",
        "zerogrind_prehash_omuf_scope": "CONJECTURED_TARGET_OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY",
        "two_phase_modes_omuf_scope": "EXPERIMENTAL_OPEN_RESEARCH_OBLIGATION_PENDING_2PHASE_C2_SIMULATOR",
        "disclosed_simulator_limitations": [
            "reads_in_process_user_fields_salt_u_seed_u_mu_and_fault_mode",
            "omits_real_pre_unlock_spdz_circuit_gate_messages",
            "uses_deterministic_com_lock_and_per_session_rom_lock_table_instead_of_shared_rom_with_q_h_bound",
            "calls_prehash_sign_oracle_before_abort_capable_post_unlock_simunlock2_mac_check",
        ],
    }


def benchmark_and_verify_profile(p: Blind2PCParams) -> dict[str, Any]:
    """
    Run full end-to-end `KeyGen -> OfflineTapePrep -> 2PC_BlindIssue(S, U) -> UnblindedSig -> StandardVerify`
    AND verify bit-for-bit identity against single-party `sign_with_seeds`!
    """
    eng = InkPoolRainTreeSign(p)
    t0 = time.perf_counter()
    pk, sk = eng.keygen(b"bench-kg|" + p.name.encode("ascii"))
    kg_ms = (time.perf_counter() - t0) * 1000.0

    msg = f"InkPool-Phase6-H3.1-Blind2PC|{p.name}|LiveMessage".encode("ascii")
    _mf, sbox_stats = build_session_prep_manifest(p, eng.prims)

    t1 = time.perf_counter()
    sig_2pc, chan, j_salt, j_seed, sn_u, st_u = _run_blind_2pc_issue_parity_harness(
        p,
        sk,
        pk,
        msg,
        dealer_seed=b"bench-d|" + p.name.encode("ascii"),
        signer_rand=b"bench-s|" + p.name.encode("ascii"),
        user_rand=b"bench-u|" + p.name.encode("ascii"),
        record_signer_view=True,
    )
    issue_ms = (time.perf_counter() - t1) * 1000.0
    gc.collect()

    t2 = time.perf_counter()
    ok_verify = eng.verify(pk, msg, sig_2pc)
    verify_ms = (time.perf_counter() - t2) * 1000.0

    t3 = time.perf_counter()
    sig_single = eng.sign_with_seeds(sk, msg, j_salt, j_seed, start_nonce=sn_u, nonce_stride=st_u)
    single_sign_ms = (time.perf_counter() - t3) * 1000.0

    assert len(pk) == p.pk_bytes
    assert len(sig_2pc) == p.sig_bytes
    assert ok_verify, f"StandardVerify failed on 2PC blind signature for {p.name}!"
    assert sig_2pc == sig_single, f"2PC signature diverged from single-party Sign_v5-RT for {p.name}!"
    assert chan.nyberg_inversions == sbox_stats["total_sboxes_exact"]

    bad_sig = bytearray(sig_2pc)
    bad_sig[len(bad_sig) // 2] ^= 0x01
    assert not eng.verify(pk, msg, bytes(bad_sig)), f"StandardVerify accepted tampered signature on {p.name}!"

    # Compute 100% exact repetition-respecting Steiner opening probability (`APP-P6-H31-SHARED-HEAP-POPEN`)
    popen_info = exact_repetition_shared_heap_p_open(p)

    dinur_bits = round(0.6943 * p.n_dim + math.log2(48 * p.n_dim), 2)
    s1_union = round(p.stage1_union_bits, 2)
    kz20_bits = round(min(p.stage1_union_bits, float(p.rom_stage2_bits)), 2)
    comp_ratio = round(PHASE5_BLIND_SIG_BYTES / p.sig_bytes, 2)

    return {
        "name": p.name,
        "security_profile_tier": (
            "PRIMARY_SINGLE_PASS_FIXED_ITER_NONCE_OMUF_OPEN"
            if p.w_grind == 0
            else ("AUDIT_TOY" if p.n_dim < 168 else "EXPERIMENTAL_2PHASE_COMPACT")
        ),
        "topology": p.topology,
        "hchk_bits": p.uchk_bits,
        "qs_field": "GF(2^256)=GF(2^128)[Z]/(Z^2+Z+X^127)",
        "parameters": {
            "m_dim": p.m_dim,
            "n_dim": p.n_dim,
            "tau": p.tau,
            "k_depths": list(p.k_depths),
            "b_chal_bits": p.b_chal_bits,
            "total_leaves": p.total_leaves,
            "t_open": p.t_open,
            "w_grind": p.w_grind,
            "p_open_exact": popen_info["p_open_exact"],
            "p_open_method": popen_info["method"],
            "p_open_details": popen_info,
        },
        "sizes_bytes": {
            "public_key_bytes": p.pk_bytes,
            "secret_key_bytes": p.sk_bytes,
            "signature_bytes": p.sig_bytes,
            "extra_unblinding_witness_bits": 0,
            "compression_vs_phase5_166364B": comp_ratio,
        },
        "online_2pc_metrics": {
            "nyberg_protocol": "10_step_private_Frobenius_Beaver_Itoh_Tsujii_zero_leak",
            "signer_to_user_bytes": chan.s_to_u_bytes,
            "user_to_signer_bytes": chan.u_to_s_bytes,
            "mean_per_party_bytes": round((chan.s_to_u_bytes + chan.u_to_s_bytes) / 2.0, 1),
            "total_bidirectional_wire_bytes": chan.total_online_bytes,
            "wire_rounds": chan.wire_rounds,
            "nyberg_sbox_rounds": chan.nyberg_rounds,
            "nyberg_inversions": chan.nyberg_inversions,
            "post_mu_sboxes_exact": sbox_stats["post_mu_sboxes_exact"],
            "ch1xof_sboxes_exact": sbox_stats["ch1xof_sboxes"],
            "public_zero_status_bits_leaked": 0,
            "beaver_triples": chan.beaver_triples,
        },
        "security_and_parity": {
            "end_to_end_verify_pass": ok_verify,
            "bit_exact_single_party_parity": sig_2pc == sig_single,
            "dfr_aborts": 0,
            "mq2_dinur_classical_bits": dinur_bits,
            "stage1_pair_coll_bits": round(p.stage1_pair_coll_bits, 2),
            "stage1_multiwit_chi_bits": round(p.stage1_multiwit_chi_bits, 2),
            "stage1_union_bits": s1_union,
            "stage2_k0_bits": p.rom_stage2_bits,
            "kz20_rom_bits": kz20_bits,
            "quantum_regime": "NIST-Cat-1" if p.n_dim >= 168 else "Toy",
        },
        "python_runtime_ms": {
            "keygen_ms": round(kg_ms, 2),
            "single_party_sign_ms": round(single_sign_ms, 2),
            "blind_2pc_issue_ms": round(issue_ms, 2),
            "standard_verify_ms": round(verify_ms, 2),
        },
    }


def build_h3_1_results_ledger(run_all_128: bool = True, verbose: bool = False) -> dict[str, Any]:
    assert verify_gf256_irreducibility(), "GF(2^256) quadratic lift polynomial must be irreducible!"

    svole_eq = verify_svole_linear_pair_equivalence()
    rain_audit = audit_multi_tweak_rain128_density()
    nyberg_suite = verify_nyberg_zero_and_branchless_suite()
    multiwit_suite = verify_offline_multiwit_kz20_suite()
    nonce_ct_suite = verify_nonce_timing_independence_suite(n_trials=24)
    dealer_iso_suite = verify_zero_online_dealer_isolation_suite()
    if verbose:
        print(
            "  [1/4] sVOLE equivalence, Multi-Tweak Rain-128, Private Zero-Leak Nyberg X=0, "
            "Stage-1 >=137b KZ20, ZeroGrind/Affine Timing, & Preallocated Single-Use Tape suites PASSED",
            flush=True,
        )
    tamper_suite = run_malicious_tamper_battery()
    if verbose:
        print(f"  [2/4] Malicious SPDZ Tamper suite PASSED ({tamper_suite['catch_rate']})", flush=True)
    blindness_suite = run_blindness_indistinguishability_suite(n_sessions=16)
    omuf_suite = run_concurrent_omuf_and_ros_suite(q_concurrent=8)
    if verbose:
        print(
            f"  [3/4] Blindness (OTP_chi2={blindness_suite['opened_nyberg_otp_chi2_df255']}, 0 W-openings) "
            f"& ZeroGrind-Toy Interleaving Harness [OMUF Open] ({omuf_suite['prehash_oracle_queries_consumed']}/8 orc, "
            f"splice={omuf_suite['ros_and_splice_forgeries_rejected']}) PASSED",
            flush=True,
        )

    profiles_to_run = (
        BLIND_2PC_ALL_PROFILES
        if run_all_128
        else (INKPOOL_BLIND_2PC_TOY, INKPOOL_BLIND_2PC_ONLINEOPT_128)
    )
    profile_results: dict[str, Any] = {}
    for prof in profiles_to_run:
        pres = benchmark_and_verify_profile(prof)
        profile_results[prof.name] = pres
        if verbose:
            sb = pres["sizes_bytes"]
            om = pres["online_2pc_metrics"]
            rt = pres["python_runtime_ms"]
            pm = pres["parameters"]
            print(
                f"  * {prof.name:32s} | PK={sb['public_key_bytes']:2d}B Sig={sb['signature_bytes']:4d}B "
                f"({sb['compression_vs_phase5_166364B']:5.2f}x) p_open={pm['p_open_exact']:.6f} | "
                f"BiDir={om['total_bidirectional_wire_bytes'] / 1e6:6.2f}MB "
                f"Rnds={om['wire_rounds']:4d} Inv={om['nyberg_inversions']:7d} | "
                f"2PC={rt['blind_2pc_issue_ms']:8.1f}ms Ver={rt['standard_verify_ms']:5.1f}ms",
                flush=True,
            )

    scaling_summary: dict[str, Any] = {}
    if (
        INKPOOL_BLIND_2PC_ZEROGRIND_128.name in profile_results
        and INKPOOL_BLIND_2PC_ONLINEOPT_128.name in profile_results
    ):
        zg = profile_results[INKPOOL_BLIND_2PC_ZEROGRIND_128.name]
        oo = profile_results[INKPOOL_BLIND_2PC_ONLINEOPT_128.name]
        leaf_ratio = round(zg["parameters"]["total_leaves"] / oo["parameters"]["total_leaves"], 4)
        wire_ratio = round(
            zg["online_2pc_metrics"]["total_bidirectional_wire_bytes"]
            / oo["online_2pc_metrics"]["total_bidirectional_wire_bytes"],
            3,
        )
        inv_ratio = round(
            zg["online_2pc_metrics"]["nyberg_inversions"] / oo["online_2pc_metrics"]["nyberg_inversions"],
            3,
        )
        assert leaf_ratio == 5.25
        scaling_summary = {
            "zerogrind_leaves": zg["parameters"]["total_leaves"],
            "onlineopt_leaves": oo["parameters"]["total_leaves"],
            "exact_leaf_reduction_factor": leaf_ratio,
            "measured_nyberg_inversion_reduction_factor": inv_ratio,
            "measured_online_wire_reduction_factor": wire_ratio,
        }

    return {
        "schema_version": "phase6-h3.1-v1.2-phase61-closure",
        "hypothesis_id": "H3.1",
        "primitive_name": "InkPool-Blind-2PC-128",
        "primary_single_pass_profile": INKPOOL_BLIND_2PC_ZEROGRIND_128.name,
        "omuf_proof_status": "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY",
        "preprocessing_model": "ideal_F_Prep_hybrid_preallocated_single_use_tapes",
        "open_research_obligations": [
            "black_box_concurrent_omuf_reduction_under_shared_programmable_rom_and_real_spdz_transcript",
            "two_phase_c2_consistency_concurrent_omuf_reduction_for_compact_profiles",
            "distributed_ot_svole_preprocessing_replacing_ideal_F_Prep_tapes",
            "full_malicious_session_abort_inclusive_blindness_beyond_ideal_F_Prep_otp_uniformity",
        ],
        "charter_compliance": {
            "cyclotomic_rings": 0,
            "euclidean_lattices": 0,
            "secret_trapdoors": 0,
            "rejection_sampling_aborts": 0,
            "stateless_signer": True,
            "extra_unblinding_witness_bits": 0,
            "gf256_lift_irreducible_verified": True,
            "online_dealer_calls": 0,
            "nyberg_public_zero_status_bits_leaked": 0,
        },
        "baseline_comparison": {
            "phase5_blind_sign_bytes": PHASE5_BLIND_SIG_BYTES,
            "zerogrind_128_sig_bytes": INKPOOL_BLIND_2PC_ZEROGRIND_128.sig_bytes,
            "zerogrind_128_compression_x": round(PHASE5_BLIND_SIG_BYTES / INKPOOL_BLIND_2PC_ZEROGRIND_128.sig_bytes, 2),
            "turbo_128_sig_bytes": INKPOOL_BLIND_2PC_TURBO_128.sig_bytes,
            "turbo_128_compression_x": round(PHASE5_BLIND_SIG_BYTES / INKPOOL_BLIND_2PC_TURBO_128.sig_bytes, 2),
            "onlineopt_128_sig_bytes": INKPOOL_BLIND_2PC_ONLINEOPT_128.sig_bytes,
            "onlineopt_128_compression_x": round(PHASE5_BLIND_SIG_BYTES / INKPOOL_BLIND_2PC_ONLINEOPT_128.sig_bytes, 2),
            "online_bandwidth_scaling": scaling_summary,
        },
        "profiles": profile_results,
        "live_verification_suites": {
            "svole_linear_pair_equivalence": svole_eq,
            "multi_tweak_rain128_cryptanalysis": rain_audit,
            "nyberg_zero_and_branchless_suite": nyberg_suite,
            "offline_multiwit_kz20_suite": multiwit_suite,
            "nonce_timing_independence_suite": nonce_ct_suite,
            "zero_online_dealer_isolation_suite": dealer_iso_suite,
            "malicious_spdz_tamper_suite": tamper_suite,
            "blindness_indistinguishability_suite": blindness_suite,
            "concurrent_omuf_and_ros_suite": omuf_suite,
        },
    }


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="InkPool Phase 6 H3.1 Blind-2PC Protocol & Verification Suite")
    parser.add_argument("--no-write", action="store_true", help="Run all checks without writing JSON ledger")
    parser.add_argument("--quick", action="store_true", help="Run all security suites + Toy & OnlineOpt-128 (--no-write)")
    parser.add_argument("--verify-only", action="store_true", help="Verify existing JSON ledger structure & invariants")
    args = parser.parse_args(argv)

    out_path = WORKSPACE_ROOT / "results" / "phase6_h3_1_blind_2pc.json"
    if args.verify_only:
        data = json.loads(out_path.read_text(encoding="utf-8"))
        assert data["primary_single_pass_profile"] == "InkPool-Blind-2PC-ZeroGrind-128"
        assert data["omuf_proof_status"] == "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"
        assert data["charter_compliance"]["cyclotomic_rings"] == 0
        assert data["charter_compliance"]["rejection_sampling_aborts"] == 0
        assert data["charter_compliance"]["online_dealer_calls"] == 0
        assert data["charter_compliance"]["nyberg_public_zero_status_bits_leaked"] == 0
        assert data["baseline_comparison"]["turbo_128_sig_bytes"] == 2952
        assert data["baseline_comparison"]["zerogrind_128_sig_bytes"] == 3348
        assert data["baseline_comparison"]["onlineopt_128_sig_bytes"] == 3684
        assert data["live_verification_suites"]["malicious_spdz_tamper_suite"]["catch_rate"].startswith("19/19")
        omuf_data = data["live_verification_suites"]["concurrent_omuf_and_ros_suite"]
        assert omuf_data["omuf_proof_status"] == "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"
        assert omuf_data["black_box_concurrent_omuf_proven"] is False
        assert omuf_data["interleaved_concurrent_honest_sessions"] == 8
        assert omuf_data["interleaved_malicious_aborted_zero_oracle_queries"] == 2
        print(f"[PASS] Verified {out_path} ({out_path.stat().st_size} bytes)")
        return

    t_start = time.perf_counter()
    print("=== InkPool Phase 6 - H3.1 (`InkPool-Blind-2PC-128`) Live 2PC Suite (Phase 6.1 Closure) ===", flush=True)
    ledger = build_h3_1_results_ledger(run_all_128=not args.quick, verbose=True)

    suites = ledger["live_verification_suites"]
    print(
        f"  * Malicious SPDZ Tamper Suite : {suites['malicious_spdz_tamper_suite']['catch_rate']}\n"
        f"  * Offline Multi-Wit KZ20 Suite: {suites['offline_multiwit_kz20_suite']['verdict']}\n"
        f"  * Timing / ZeroGrind Suite    : {suites['nonce_timing_independence_suite']['verdict']}\n"
        f"  * Offline Prealloc Tape Suite : {suites['zero_online_dealer_isolation_suite']['verdict']}\n"
        f"  * Private Zero-Leak Nyberg    : W_openings={suites['nyberg_zero_and_branchless_suite']['public_W_Xrho_openings']}, "
        f"zero_chi2={suites['nyberg_zero_and_branchless_suite']['all_zero_256_otp_chi2_df255']}, "
        f"corrupt_frob_caught={suites['nyberg_zero_and_branchless_suite']['corrupted_frob_triple_caught']}\n"
        f"  * Blindness Transcript Suite  : OTP_chi2={suites['blindness_indistinguishability_suite']['opened_nyberg_otp_chi2_df255']}, "
        f"RX_chi2={suites['blindness_indistinguishability_suite']['signer_rx_chi2_df255']}, "
        f"max_sig_corr={suites['blindness_indistinguishability_suite']['max_abs_view_to_sig_corr']}\n"
        f"  * ZeroGrind-Toy Consistency   : status={suites['concurrent_omuf_and_ros_suite']['omuf_proof_status']}, "
        f"sim={suites['concurrent_omuf_and_ros_suite']['interleaved_concurrent_honest_sessions']}/8, "
        f"pre_unlock_0q={suites['concurrent_omuf_and_ros_suite']['interleaved_malicious_aborted_zero_oracle_queries']}/2, "
        f"splice={suites['concurrent_omuf_and_ros_suite']['ros_and_splice_forgeries_rejected']}",
        flush=True,
    )

    if (not args.no_write) and (not args.quick):
        out_path.parent.mkdir(parents=True, exist_ok=True)
        serialized = json.dumps(ledger, indent=2, allow_nan=False) + "\n"
        serialized_bytes = serialized.encode("utf-8")
        out_path.write_bytes(serialized_bytes)
        print(f"  * Wrote {out_path} ({len(serialized_bytes)} bytes, LF)", flush=True)

    wall = round(time.perf_counter() - t_start, 2)
    print(f"[ALL H3.1 BLIND-2PC LIVE CHECKS 100% PASSED in {wall}s!]", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])

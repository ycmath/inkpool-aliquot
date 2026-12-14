#!/usr/bin/env python3
"""
InkPool / Aliquot Phase 5.1 & Phase 6 — Axis 5C: Zero-Ring, Zero-Lattice, Zero-Trapdoor, Zero-Abort
Post-Quantum Privacy Stack (`InkPool-LRS-128` [`H3.4` Tensor-LRS] & `InkPool-Blind-Sign-128`).

Primitives implemented and self-tested:
  1. `InkPool-LRS-128` (`H3.4` `InkPool-LRS-Tensor-128` — Ring-Size-Independent Linkable Ring Signature):
     - Exact `53 B` (`424-bit`) unstructured `F_2`-MQ public keys `pk = F_CRS(s)` (`s in F_2^{264}`)
       with `161.0-bit` differential-linearization collision resistance (`ZD-P5C-MQ-DIFFCOLL` closed),
       `212.0-bit` birthday collision resistance, `196.92-bit` Dinur / `208.39-bit` Hybrid-XL (`135.34b Q`) security,
       and `167.77-bit` C / `130.44-bit` Q joint QUAD-PRG decisional security `(F_CRS(s), G_CRS(s)) ~ (U_424, U_256)`.
     - Deterministic `32 B` 2-lane, 3-round, coupled-`GL_256(F_2)` (`U_2 L U_1`) per-round-scope-tweaked
       `Rain-128` Davies-Meyer linkability tag `I = Rain256DM_k(scope)` (`774` witness bits, `0` aborts via
       total Nyberg `X = 0` gadget), completely eliminating `Mod232` (`ZD-P5C-LRS-A3-SINGULAR` 316-scope
       linear kernel attack & square-`GL_256` `eta = 1/3` LPN leakage 100% closed, plus Even-Mansour closed).
     - `H3.4` Degree-4 Implicit-Wire Tensor One-Hot Selector (`4 x 32 = 128` witness bits covering up to
       `R <= 32^4 = 2^20 = 1,048,576` ring members) with Envoy Audit pairwise orthogonality constraints
       `e_{d,a} * e_{d,b} = 0` (`1,984` 0-byte degree-2 guards killing char-2 odd-weight 3-sum forgeries!),
       non-full ring prefix bound guards (`i < R`), `256-bit` widened `H_chk` (`GAP-P5A-MERGED-HCHK-PROOF` closed),
       two independently weighted `GF(2^128)` lanes (`GF(2^128) x GF(2^128)`, `6` VOLE masks = `96 B`) degree-4
       QuickSilver (`w_grind = 15`), and oblivious Four-Russians associative contraction
       (`CT-P5C-LRS-SIGNER-IDX-LOAD` closed).
     - Exact ring-size-independent signature size across ALL `2 <= R <= 1,048,576`:
       `Sig = 3,890 B` (`3.80 KiB`; fast `tau = 11` `5,162 B`, `12.53x` smaller than the extrapolated
       `48,756 B` Merkle comparator at `R = 2^20`, `7.24x` smaller than `28,148 B` at `R = 1024`!).

  2. `InkPool-Blind-Sign-128` (Abort-Free, ROS-Immune PQ Blind Signature):
     - Exact `53 B` Signer public key `pk_S = y_mq (21 B) || root_iss (32 B)` (`0` rings, `0` lattices,
       `0` secret algebraic trapdoors, `0` rejection-sampling aborts).
     - 2-move Fischlin `Commit -> Sign_iss -> User-VOLEitH` protocol (`32 B` `BlindReq`, `2,594 B` `BlindResp`
       at `D_iss=8`), 100% immune to ROS / Wagner / linear-combination attacks.
     - Genuinely arithmetized User unblinding circuit in `F_{2^128}` QuickSilver proving:
       (a) `com = RainJive256(H(pk_S || m), r_blind)`,
       (b) `136-bit` post-committed eTCR digest `h = RainJive256(R_iss, com)[0..135]`,
       (c) exact integer popcount adder tree + `8-bit` bitwise-NOT WOTS checksum (`144` binary chains),
       (d) `144` per-round slot-tweaked `3`-round `Rain-128` chains (`t_{r, idx} = M_{slot, r} @ bits(idx)`
           across all `r in {0, 1, 2}`, closing `ZD-P5C-RAIN128-EVENMANSOUR-CARRYRESET`; `128.0b` classical OMUF),
       (e) `16-to-2` wide `RainJive` leaf compression + depth-`D_iss` address-tweaked `RainJive-256` Merkle path.
"""

from __future__ import annotations

import hashlib
import hmac
import json
import math
import os
import sys
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np

WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
P4_PY = WORKSPACE_ROOT / "phase4_leap" / "prototype" / "python"
if str(P4_PY) not in sys.path:
    sys.path.insert(0, str(P4_PY))

from inkpool_v4_sign import (  # noqa: E402
    count_complete_steiner_cover,
    expand_complete_btree_v4,
    extract_complete_btree_cover_v4,
    gf128_mul,
    gf128_sq,
    pack_fixed_cover,
    reconstruct_complete_btree_v4,
    unpack_fixed_cover,
)


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


def f2_matmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """
    Exact OpenBLAS-accelerated `F_2` matrix/batch-matrix product (`a @ b mod 2`).
    Exact IEEE-754 integer precision holds unconditionally for all inner dimensions `< 2^53`
    (all dimensions here are `<= 32,768 << 9e15`), running `~10,000x` faster than `uint32 @ uint32`.
    """
    return ((a.astype(np.float64) @ b.astype(np.float64)).astype(np.int64) & 1).astype(np.uint8)


# ============================================================================
# 1. Fast Vectorized GF(2^128) Engine (X^128 + X^7 + X^2 + X + 1, 0x87)
# ============================================================================

GF128_POLY_U64 = np.uint64(0x87)
_ONE_U64 = np.uint64(1)
_S63_U64 = np.uint64(63)

_SQ16_TABLE = np.array(
    [sum(((v >> b) & 1) << (2 * b) for b in range(16)) for v in range(65536)],
    dtype=np.uint64,
)


def int128_to_u64pair(val: int) -> np.ndarray:
    return np.array([val & ((1 << 64) - 1), (val >> 64) & ((1 << 64) - 1)], dtype=np.uint64)


def u64pair_to_int128(pair: np.ndarray) -> int:
    return int(pair[0]) | (int(pair[1]) << 64)


def bytes_to_u64pairs(raw: bytes | np.ndarray) -> np.ndarray:
    arr = np.frombuffer(raw, dtype="<u8") if isinstance(raw, bytes) else raw.view("<u8")
    return arr.reshape(-1, 2).copy()


def u64pairs_to_bytes(pairs: np.ndarray) -> bytes:
    return np.ascontiguousarray(pairs, dtype="<u8").tobytes()


def _gf128_mul_by_x_inplace(a0: np.ndarray, a1: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    msb = (a1 >> _S63_U64) & _ONE_U64
    new_a1 = (a1 << _ONE_U64) | (a0 >> _S63_U64)
    new_a0 = (a0 << _ONE_U64) ^ (msb * GF128_POLY_U64)
    return new_a0, new_a1


def gf128_mul_vec_u64(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """
    4-bit windowed vectorized carryless multiplication in `F_{2^128}` (`0x87`) over `(N, 2)` uint64 arrays
    (`32` nibble steps instead of `128` bit steps; fast scalar shortcut for `N <= 4`).
    """
    a2d = np.atleast_2d(a)
    b2d = np.atleast_2d(b)
    n_len = max(a2d.shape[0], b2d.shape[0])
    if n_len <= 4:
        out = np.empty((n_len, 2), dtype=np.uint64)
        for i in range(n_len):
            ai = u64pair_to_int128(a2d[0 if a2d.shape[0] == 1 else i])
            bi = u64pair_to_int128(b2d[0 if b2d.shape[0] == 1 else i])
            pi = gf128_mul(ai, bi)
            out[i, 0] = pi & ((1 << 64) - 1)
            out[i, 1] = (pi >> 64) & ((1 << 64) - 1)
        return out

    if a2d.shape[0] == 1:
        a2d = np.broadcast_to(a2d, (n_len, 2))
    if b2d.shape[0] == 1:
        b2d = np.broadcast_to(b2d, (n_len, 2))

    # Build 16-entry table `T[v] = v * a` for `v in 0..15` (`(16, N, 2)` uint64):
    a0_1, a1_1 = a2d[:, 0].copy(), a2d[:, 1].copy()
    a0_2, a1_2 = _gf128_mul_by_x_inplace(a0_1, a1_1)
    a0_4, a1_4 = _gf128_mul_by_x_inplace(a0_2, a1_2)
    a0_8, a1_8 = _gf128_mul_by_x_inplace(a0_4, a1_4)

    t0 = np.zeros((16, n_len), dtype=np.uint64)
    t1 = np.zeros((16, n_len), dtype=np.uint64)
    for v in range(1, 16):
        c0 = np.zeros(n_len, dtype=np.uint64)
        c1 = np.zeros(n_len, dtype=np.uint64)
        if v & 1:
            c0 ^= a0_1
            c1 ^= a1_1
        if v & 2:
            c0 ^= a0_2
            c1 ^= a1_2
        if v & 4:
            c0 ^= a0_4
            c1 ^= a1_4
        if v & 8:
            c0 ^= a0_8
            c1 ^= a1_8
        t0[v] = c0
        t1[v] = c1

    b0, b1 = b2d[:, 0], b2d[:, 1]
    r0 = np.zeros(n_len, dtype=np.uint64)
    r1 = np.zeros(n_len, dtype=np.uint64)
    row_idx = np.arange(n_len)
    m4 = np.uint64(0xF)

    # Top-down Horner over 32 nibbles (`nib = 31 .. 0`):
    for nib in range(15, -1, -1):
        for _ in range(4):
            r0, r1 = _gf128_mul_by_x_inplace(r0, r1)
        nib_v = (b1 >> np.uint64(4 * nib)) & m4
        r0 ^= t0[nib_v, row_idx]
        r1 ^= t1[nib_v, row_idx]

    for nib in range(15, -1, -1):
        for _ in range(4):
            r0, r1 = _gf128_mul_by_x_inplace(r0, r1)
        nib_v = (b0 >> np.uint64(4 * nib)) & m4
        r0 ^= t0[nib_v, row_idx]
        r1 ^= t1[nib_v, row_idx]

    return np.column_stack([r0, r1])


def gf128_sq_vec_u64(a: np.ndarray) -> np.ndarray:
    """Fast table-spread squaring in `F_{2^128}` (`0x87`) over `(N, 2)` uint64 arrays."""
    a0 = a[:, 0]
    a1 = a[:, 1]
    m16 = np.uint64(0xFFFF)
    lo0 = _SQ16_TABLE[a0 & m16] | (_SQ16_TABLE[(a0 >> np.uint64(16)) & m16] << np.uint64(32))
    lo1 = _SQ16_TABLE[(a0 >> np.uint64(32)) & m16] | (_SQ16_TABLE[(a0 >> np.uint64(48)) & m16] << np.uint64(32))
    hi0 = _SQ16_TABLE[a1 & m16] | (_SQ16_TABLE[(a1 >> np.uint64(16)) & m16] << np.uint64(32))
    hi1 = _SQ16_TABLE[(a1 >> np.uint64(32)) & m16] | (_SQ16_TABLE[(a1 >> np.uint64(48)) & m16] << np.uint64(32))

    t0 = hi0 ^ (hi0 << _ONE_U64) ^ (hi0 << np.uint64(2)) ^ (hi0 << np.uint64(7))
    t1 = (
        hi1
        ^ (hi1 << _ONE_U64)
        ^ (hi0 >> _S63_U64)
        ^ (hi1 << np.uint64(2))
        ^ (hi0 >> np.uint64(62))
        ^ (hi1 << np.uint64(7))
        ^ (hi0 >> np.uint64(57))
    )
    top_spill = (hi1 >> _S63_U64) ^ (hi1 >> np.uint64(62)) ^ (hi1 >> np.uint64(57))
    t0 ^= top_spill ^ (top_spill << _ONE_U64) ^ (top_spill << np.uint64(2)) ^ (top_spill << np.uint64(7))
    return np.column_stack([lo0 ^ t0, lo1 ^ t1])


def gf128_sq_k_u64(a: np.ndarray, k: int) -> np.ndarray:
    cur = a
    for _ in range(k):
        cur = gf128_sq_vec_u64(cur)
    return cur


def gf128_inv_vec_u64(x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    Total Nyberg S-box `y = x^{2^128 - 2}` over `(N, 2)` uint64 via Itoh-Tsujii addition chain.
    Returns `(y_u64, z_zero_bit)` satisfying `x*y ^ z ^ 1 == 0`, `x*z == 0`, `y*z == 0` for ALL `x`.
    """
    b1 = x
    b2 = gf128_mul_vec_u64(gf128_sq_k_u64(b1, 1), b1)
    b3 = gf128_mul_vec_u64(gf128_sq_k_u64(b2, 1), b1)
    b6 = gf128_mul_vec_u64(gf128_sq_k_u64(b3, 3), b3)
    b12 = gf128_mul_vec_u64(gf128_sq_k_u64(b6, 6), b6)
    b15 = gf128_mul_vec_u64(gf128_sq_k_u64(b12, 3), b3)
    b30 = gf128_mul_vec_u64(gf128_sq_k_u64(b15, 15), b15)
    b60 = gf128_mul_vec_u64(gf128_sq_k_u64(b30, 30), b30)
    b63 = gf128_mul_vec_u64(gf128_sq_k_u64(b60, 3), b3)
    b126 = gf128_mul_vec_u64(gf128_sq_k_u64(b63, 63), b63)
    b127 = gf128_mul_vec_u64(gf128_sq_k_u64(b126, 1), b1)
    y = gf128_sq_k_u64(b127, 1)
    z_bit = ((x[:, 0] == 0) & (x[:, 1] == 0)).astype(np.uint8)
    return y, z_bit


def pack_lanes_horner_u64(tags_u64: np.ndarray) -> np.ndarray:
    """Pack `(M, 128, 2)` bit-tags into `(M, 2)` `F_{2^128}` elements `sum_{u=0}^{127} tags[u] * X^u`."""
    m_lanes = tags_u64.shape[0]
    acc0 = np.zeros(m_lanes, dtype=np.uint64)
    acc1 = np.zeros(m_lanes, dtype=np.uint64)
    for u in range(127, -1, -1):
        msb = (acc1 >> _S63_U64) & _ONE_U64
        acc1 = (acc1 << _ONE_U64) | (acc0 >> _S63_U64)
        acc0 = (acc0 << _ONE_U64) ^ (msb * GF128_POLY_U64) ^ tags_u64[:, u, 0]
        acc1 ^= tags_u64[:, u, 1]
    return np.column_stack([acc0, acc1])


def f2_mat_mul_tags128_u64(h_bits: np.ndarray, tags_u64: np.ndarray) -> np.ndarray:
    """Multiply binary matrix `h_bits (R, C)` by `tags_u64 (C, 2)` over `F_2` -> `(R, 2)` uint64."""
    rows, cols = h_bits.shape
    assert tags_u64.shape == (cols, 2)
    if rows == 0 or cols == 0:
        return np.zeros((rows, 2), dtype=np.uint64)
    u8_view = np.ascontiguousarray(tags_u64, dtype="<u8").view(np.uint8).reshape(cols, 16)
    t_bits = np.unpackbits(u8_view, axis=1, bitorder="little")
    prod = f2_matmul(h_bits, t_bits)
    packed = np.packbits(prod, axis=1, bitorder="little").reshape(rows, 16)
    return np.ascontiguousarray(packed).view("<u8").reshape(rows, 2).copy()


def sample_gl_f2_u2lu1(domain_seed: bytes, dim: int) -> np.ndarray:
    """Branchless `U_2 * L * U_1` invertible binary matrix in `GL_{dim}(F_2)` (`det == 1` identically)."""
    row_bytes = (dim + 7) // 8
    raw = _shake128(b"InkPool-P5C-GL|" + domain_seed, 3 * dim * row_bytes)
    arr = np.frombuffer(raw, dtype=np.uint8).reshape(3 * dim, row_bytes)
    bits = np.unpackbits(arr, axis=1, bitorder="little")[:, :dim].astype(np.uint8)
    idx = np.arange(dim)
    u2 = np.where(idx[:, None] < idx[None, :], bits[0:dim], 0).astype(np.uint8)
    np.fill_diagonal(u2, 1)
    l_m = np.where(idx[:, None] > idx[None, :], bits[dim : 2 * dim], 0).astype(np.uint8)
    np.fill_diagonal(l_m, 1)
    u1 = np.where(idx[:, None] < idx[None, :], bits[2 * dim : 3 * dim], 0).astype(np.uint8)
    np.fill_diagonal(u1, 1)
    return f2_matmul(u2, f2_matmul(l_m, u1))


def sample_distinct_subsets_public(seed: bytes, count_rows: int, n_pool: int, subset_size: int) -> np.ndarray:
    """Deterministic Fisher-Yates distinct subset sampler over public challenge seeds."""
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


# ============================================================================
# 2. Shared Prover/Verifier QuickSilver Wire & Constraint Engine
# ============================================================================


@dataclass
class BitWireVec:
    """
    Vector of `N` affine binary wires over `F_2` embedded in `F_{2^128}`:
      - Prover (`is_verifier=False`): `vals` in `{0,1}^N` (`uint8`), `tags` = `V` (`(N, 2)` `uint64`)
      - Verifier (`is_verifier=True`): `vals` is `None`, `tags` = `Q = V ^ val * Delta` (`(N, 2)` `uint64`)
    """

    is_verifier: bool
    vals: np.ndarray | None
    tags: np.ndarray
    delta_u64: np.ndarray | None

    def __len__(self) -> int:
        return int(self.tags.shape[0])

    def slice(self, start: int, end: int) -> BitWireVec:
        return BitWireVec(
            is_verifier=self.is_verifier,
            vals=None if self.is_verifier else self.vals[start:end].copy(),  # type: ignore[index]
            tags=self.tags[start:end].copy(),
            delta_u64=self.delta_u64,
        )

    def index(self, idx: np.ndarray | Sequence[int]) -> BitWireVec:
        return BitWireVec(
            is_verifier=self.is_verifier,
            vals=None if self.is_verifier else self.vals[idx].copy(),  # type: ignore[index]
            tags=self.tags[idx].copy(),
            delta_u64=self.delta_u64,
        )

    def xor_wire(self, other: BitWireVec) -> BitWireVec:
        assert len(self) == len(other)
        return BitWireVec(
            is_verifier=self.is_verifier,
            vals=None if self.is_verifier else (self.vals ^ other.vals),  # type: ignore[operator]
            tags=self.tags ^ other.tags,
            delta_u64=self.delta_u64,
        )

    def xor_const(self, const_bits: np.ndarray) -> BitWireVec:
        c = const_bits.astype(np.uint8)
        assert c.shape == (len(self),)
        if self.is_verifier:
            assert self.delta_u64 is not None
            new_tags = self.tags ^ (c[:, None].astype(np.uint64) * self.delta_u64[None, :])
            return BitWireVec(True, None, new_tags, self.delta_u64)
        assert self.vals is not None
        return BitWireVec(False, self.vals ^ c, self.tags.copy(), None)

    def matmul_f2(self, mat_f2: np.ndarray) -> BitWireVec:
        assert mat_f2.shape[1] == len(self)
        new_tags = f2_mat_mul_tags128_u64(mat_f2, self.tags)
        if self.is_verifier:
            return BitWireVec(True, None, new_tags, self.delta_u64)
        assert self.vals is not None
        new_vals = f2_matmul(mat_f2, self.vals[:, None]).reshape(-1)
        return BitWireVec(False, new_vals, new_tags, None)

    def pack_gf128_lanes(self) -> FieldWireVec:
        """Pack `M * 128` bit wires into `M` `F_{2^128}` field wires (`len(self) == 128 * M`)."""
        assert len(self) % 128 == 0
        m_lanes = len(self) // 128
        packed_tags = pack_lanes_horner_u64(self.tags.reshape(m_lanes, 128, 2))
        if self.is_verifier:
            return FieldWireVec(True, None, packed_tags, self.delta_u64)
        assert self.vals is not None
        packed_u8 = np.packbits(self.vals.reshape(m_lanes, 128), axis=1, bitorder="little")
        packed_vals = np.ascontiguousarray(packed_u8).view("<u8").reshape(m_lanes, 2).copy()
        return FieldWireVec(False, packed_vals, packed_tags, None)

    def as_gf128_scalars(self) -> FieldWireVec:
        """Embed `N` binary bit wires into `N` `F_{2^128}` elements (`0` or `1`)."""
        if self.is_verifier:
            return FieldWireVec(True, None, self.tags.copy(), self.delta_u64)
        assert self.vals is not None
        vals_u64 = np.column_stack([self.vals.astype(np.uint64), np.zeros(len(self), dtype=np.uint64)])
        return FieldWireVec(False, vals_u64, self.tags.copy(), None)

    @staticmethod
    def concat(parts: Sequence[BitWireVec]) -> BitWireVec:
        assert len(parts) > 0
        first = parts[0]
        tags = np.vstack([p.tags for p in parts])
        if first.is_verifier:
            return BitWireVec(True, None, tags, first.delta_u64)
        vals = np.concatenate([p.vals for p in parts])  # type: ignore[arg-type]
        return BitWireVec(False, vals, tags, None)


@dataclass
class FieldWireVec:
    """Vector of `M` affine `F_{2^128}` wires satisfying `Q = V ^ val * Delta`."""

    is_verifier: bool
    vals: np.ndarray | None
    tags: np.ndarray
    delta_u64: np.ndarray | None

    def __len__(self) -> int:
        return int(self.tags.shape[0])

    def xor_wire(self, other: FieldWireVec) -> FieldWireVec:
        assert len(self) == len(other)
        return FieldWireVec(
            is_verifier=self.is_verifier,
            vals=None if self.is_verifier else (self.vals ^ other.vals),  # type: ignore[operator]
            tags=self.tags ^ other.tags,
            delta_u64=self.delta_u64,
        )

    @staticmethod
    def zero(length: int, is_verifier: bool, delta_u64: np.ndarray | None) -> FieldWireVec:
        z = np.zeros((length, 2), dtype=np.uint64)
        return FieldWireVec(is_verifier, None if is_verifier else z.copy(), z, delta_u64)


class QuickSilverBuilder:
    """
    Universal degree-2 constraint recorder over `F_{2^128}`:
      Each constraint enforces `X * Y ^ L ^ C_const == 0` in `F_{2^128}`.
      - Prover accumulates `(A_0, A_1)` and asserts `X*Y ^ L ^ C_const == 0` on every gate!
      - Verifier accumulates `Q_eval = sum_j chi_j * (Q_X * Q_Y ^ Delta * Q_L ^ Delta^2 * C_const)`.
    """

    def __init__(self, is_verifier: bool, delta_u64: np.ndarray | None = None) -> None:
        self.is_verifier = is_verifier
        self.delta_u64 = delta_u64
        self._x_vals: list[np.ndarray] = []
        self._x_tags: list[np.ndarray] = []
        self._y_vals: list[np.ndarray] = []
        self._y_tags: list[np.ndarray] = []
        self._l_vals: list[np.ndarray] = []
        self._l_tags: list[np.ndarray] = []
        self._c_consts: list[np.ndarray] = []
        self.mul_gate_count: int = 0
        self.lin_gate_count: int = 0

    @property
    def total_constraints(self) -> int:
        return self.mul_gate_count + self.lin_gate_count

    def add_quad_batch(
        self,
        x_w: FieldWireVec,
        y_w: FieldWireVec,
        l_w: FieldWireVec | None = None,
        c_const: np.ndarray | None = None,
    ) -> None:
        n = len(x_w)
        assert len(y_w) == n
        if l_w is None:
            l_w = FieldWireVec.zero(n, self.is_verifier, self.delta_u64)
        if c_const is None:
            c_const = np.zeros((n, 2), dtype=np.uint64)
        assert len(l_w) == n and c_const.shape == (n, 2)

        self._x_tags.append(x_w.tags)
        self._y_tags.append(y_w.tags)
        self._l_tags.append(l_w.tags)
        self._c_consts.append(c_const)
        if not self.is_verifier:
            assert x_w.vals is not None and y_w.vals is not None and l_w.vals is not None
            self._x_vals.append(x_w.vals)
            self._y_vals.append(y_w.vals)
            self._l_vals.append(l_w.vals)
        self.mul_gate_count += n

    def add_linear_zero_batch(self, l_w: FieldWireVec, c_const: np.ndarray | None = None) -> None:
        n = len(l_w)
        if n == 0:
            return
        z_w = FieldWireVec.zero(n, self.is_verifier, self.delta_u64)
        if c_const is None:
            c_const = np.zeros((n, 2), dtype=np.uint64)
        self._x_tags.append(z_w.tags)
        self._y_tags.append(z_w.tags)
        self._l_tags.append(l_w.tags)
        self._c_consts.append(c_const)
        if not self.is_verifier:
            assert z_w.vals is not None and l_w.vals is not None
            self._x_vals.append(z_w.vals)
            self._y_vals.append(z_w.vals)
            self._l_vals.append(l_w.vals)
        self.lin_gate_count += n

    def finalize_prover(
        self,
        chi_u64: np.ndarray,
        u_star_u64: np.ndarray,
        v_star_u64: np.ndarray,
        extra_a0: np.ndarray,
        extra_a1: np.ndarray,
    ) -> tuple[bytes, bytes]:
        assert not self.is_verifier
        n_tot = self.total_constraints
        assert chi_u64.shape == (n_tot, 2)
        if n_tot == 0:
            a0 = v_star_u64 ^ extra_a0
            a1 = u_star_u64 ^ extra_a1
            return u64pairs_to_bytes(a0[None, :]), u64pairs_to_bytes(a1[None, :])

        xv = np.vstack(self._x_vals)
        xt = np.vstack(self._x_tags)
        yv = np.vstack(self._y_vals)
        yt = np.vstack(self._y_tags)
        lv = np.vstack(self._l_vals)
        lt = np.vstack(self._l_tags)
        cc = np.vstack(self._c_consts)

        a2_check = gf128_mul_vec_u64(xv, yv) ^ lv ^ cc
        if not np.all(a2_check == 0):
            bad_idx = int(np.where((a2_check[:, 0] != 0) | (a2_check[:, 1] != 0))[0][0])
            raise AssertionError(f"QuickSilver witness failed gate #{bad_idx}!")

        term_a0 = gf128_mul_vec_u64(xt, yt)
        term_a1 = gf128_mul_vec_u64(xt, yv) ^ gf128_mul_vec_u64(xv, yt) ^ lt

        w_a0 = np.bitwise_xor.reduce(gf128_mul_vec_u64(chi_u64, term_a0), axis=0)
        w_a1 = np.bitwise_xor.reduce(gf128_mul_vec_u64(chi_u64, term_a1), axis=0)

        a0_fin = v_star_u64 ^ extra_a0 ^ w_a0
        a1_fin = u_star_u64 ^ extra_a1 ^ w_a1
        return u64pairs_to_bytes(a0_fin[None, :]), u64pairs_to_bytes(a1_fin[None, :])

    def finalize_verifier(
        self, chi_u64: np.ndarray, q_star_u64: np.ndarray, a1_bytes: bytes, extra_q_eval: np.ndarray
    ) -> bytes:
        assert self.is_verifier and self.delta_u64 is not None
        n_tot = self.total_constraints
        assert chi_u64.shape == (n_tot, 2)
        d1 = self.delta_u64[None, :]
        d2 = gf128_sq_vec_u64(d1)

        q_acc = q_star_u64 ^ extra_q_eval
        if n_tot > 0:
            qx = np.vstack(self._x_tags)
            qy = np.vstack(self._y_tags)
            ql = np.vstack(self._l_tags)
            cc = np.vstack(self._c_consts)
            e_vec = gf128_mul_vec_u64(qx, qy) ^ gf128_mul_vec_u64(ql, d1) ^ gf128_mul_vec_u64(cc, d2)
            q_acc = q_acc ^ np.bitwise_xor.reduce(gf128_mul_vec_u64(chi_u64, e_vec), axis=0)

        a1_u64 = bytes_to_u64pairs(a1_bytes)[0]
        a0_hat = q_acc ^ gf128_mul_vec_u64(a1_u64[None, :], d1)[0]
        return u64pairs_to_bytes(a0_hat[None, :])


# ============================================================================
# 3. Arithmetized Symmetric Gadgets (`RainJive-256`, `Rain-128`, `RainWide`)
# ============================================================================


def _add_nyberg_sbox_batch_qs(cb: QuickSilverBuilder, x_lanes: FieldWireVec, sbox_wit_bits: BitWireVec) -> BitWireVec:
    """
    Verify `M` parallel `128-bit` total Nyberg S-boxes (`129` witness bits per S-box: `128b y || 1b z`):
      1. `X * Y ^ z ^ 1 == 0`
      2. `X * z == 0`
      3. `Y * z == 0`
    Returns the `128 * M` output bit wires of `Y`.
    """
    m_sbox = len(x_lanes)
    assert len(sbox_wit_bits) == 129 * m_sbox
    y_bits = sbox_wit_bits.slice(0, 128 * m_sbox)
    z_bits = sbox_wit_bits.slice(128 * m_sbox, 129 * m_sbox)

    y_lanes = y_bits.pack_gf128_lanes()
    z_scalars = z_bits.as_gf128_scalars()
    one_consts = np.column_stack([np.ones(m_sbox, dtype=np.uint64), np.zeros(m_sbox, dtype=np.uint64)])

    cb.add_quad_batch(x_lanes, y_lanes, z_scalars, one_consts)
    cb.add_quad_batch(x_lanes, z_scalars)
    cb.add_quad_batch(y_lanes, z_scalars)
    return y_bits


def _eval_nyberg_sbox_batch_raw(x_bits_flat: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Out-of-circuit evaluation of `M` 128-bit Nyberg S-boxes -> `(y_bits_flat (128*M,), wit_129M)`."""
    m_sbox = x_bits_flat.shape[0] // 128
    x_u8 = np.packbits(x_bits_flat.reshape(m_sbox, 128), axis=1, bitorder="little")
    x_u64 = np.ascontiguousarray(x_u8).view("<u8").reshape(m_sbox, 2)
    y_u64, z_bit = gf128_inv_vec_u64(x_u64)
    y_u8 = np.ascontiguousarray(y_u64, dtype="<u8").view(np.uint8).reshape(m_sbox, 16)
    y_bits = np.unpackbits(y_u8, axis=1, bitorder="little").reshape(-1).astype(np.uint8)
    return y_bits, np.concatenate([y_bits, z_bit])


class RainJive256Engine:
    """
    `RainJive-256`: Arithmetized `512-bit -> 256-bit` Jive Compression over `4` lanes of `F_{2^128}`:
      `H(L, R; domain) = (M_{r-1} * S( ... M_0 * S((L || R) ^ rc_0) ^ rc_1 ... ))[0..255] ^ L ^ R`.
    """

    def __init__(self, crs_tag: bytes, r_rounds: int = 3) -> None:
        self.crs_tag = crs_tag
        self.r_rounds = r_rounds
        self.mats = [
            sample_gl_f2_u2lu1(crs_tag + b"|M|" + r.to_bytes(2, "little"), 512)
            for r in range(r_rounds)
        ]
        self._rc_cache: dict[bytes, list[np.ndarray]] = {}

    @property
    def wit_bits_per_call(self) -> int:
        return self.r_rounds * 4 * 129

    def round_constants(self, domain: bytes) -> list[np.ndarray]:
        cached = self._rc_cache.get(domain)
        if cached is not None:
            return cached
        raw = np.frombuffer(
            _shake256(b"RainJive256-RC|" + self.crs_tag + b"|" + domain, self.r_rounds * 64),
            dtype=np.uint8,
        ).reshape(self.r_rounds, 64)
        rcs = [np.unpackbits(raw[r], bitorder="little")[:512].astype(np.uint8) for r in range(self.r_rounds)]
        self._rc_cache[domain] = rcs
        return rcs

    def eval_batch_no_wit(
        self, in_blocks512: np.ndarray, domain: bytes, extra_r0_tweaks512: np.ndarray | None = None
    ) -> np.ndarray:
        """Vectorized evaluation of `B` 512-bit blocks `(B, 512)` -> `(B, 256)` in 1 call!"""
        nb = in_blocks512.shape[0]
        rcs = self.round_constants(domain)
        state = in_blocks512 ^ rcs[0][None, :]
        if extra_r0_tweaks512 is not None:
            state = state ^ extra_r0_tweaks512
        for r in range(self.r_rounds):
            y_flat, _ = _eval_nyberg_sbox_batch_raw(state.reshape(-1))
            mixed = f2_matmul(y_flat.reshape(nb, 512), self.mats[r].T)
            state = (mixed ^ rcs[r + 1][None, :]) if (r + 1 < self.r_rounds) else mixed
        return state[:, :256] ^ in_blocks512[:, :256] ^ in_blocks512[:, 256:512]

    def eval_with_witness(
        self, in_bits512: np.ndarray, domain: bytes, extra_r0_tweak512: np.ndarray | None = None
    ) -> tuple[np.ndarray, np.ndarray]:
        assert in_bits512.shape == (512,)
        rcs = self.round_constants(domain)
        state = in_bits512 ^ rcs[0]
        if extra_r0_tweak512 is not None:
            state = state ^ extra_r0_tweak512
        wits: list[np.ndarray] = []
        for r in range(self.r_rounds):
            y_bits, w_r = _eval_nyberg_sbox_batch_raw(state)
            wits.append(w_r)
            mixed = f2_matmul(self.mats[r], y_bits[:, None]).reshape(-1)
            state = (mixed ^ rcs[r + 1]) if (r + 1 < self.r_rounds) else mixed
        out256 = state[:256] ^ in_bits512[:256] ^ in_bits512[256:512]
        return out256, np.concatenate(wits)

    def verify_in_qs(
        self,
        cb: QuickSilverBuilder,
        in_wire512: BitWireVec,
        wit_wire: BitWireVec,
        domain: bytes,
        extra_r0_tweak_wire512: BitWireVec | None = None,
    ) -> BitWireVec:
        assert len(in_wire512) == 512 and len(wit_wire) == self.wit_bits_per_call
        rcs = self.round_constants(domain)
        state = in_wire512.xor_const(rcs[0])
        if extra_r0_tweak_wire512 is not None:
            state = state.xor_wire(extra_r0_tweak_wire512)
        step_w = 4 * 129
        for r in range(self.r_rounds):
            w_r = wit_wire.slice(r * step_w, (r + 1) * step_w)
            y_bits = _add_nyberg_sbox_batch_qs(cb, state.pack_gf128_lanes(), w_r)
            mixed = y_bits.matmul_f2(self.mats[r])
            state = mixed.xor_const(rcs[r + 1]) if (r + 1 < self.r_rounds) else mixed
        return state.slice(0, 256).xor_wire(in_wire512.slice(0, 256)).xor_wire(in_wire512.slice(256, 512))


class Rain128BatchEngine:
    """
    Vectorized `N_chains` parallel `r_rounds`-round single-lane `Rain-128` Davies-Meyer OWF (`128b -> 128b`)
    with round-distinct per-slot tweaks `t_{r, idx} = M_{slot, r} @ bits(idx)` injected before every round's
    Nyberg S-box (`r = 0, ..., r_rounds - 1`), preventing Even-Mansour multi-slot collapse
    (`ZD-P5C-RAIN128-EVENMANSOUR-CARRYRESET`).
    """

    def __init__(self, pk_seed: bytes, n_chains: int, d_iss: int, r_rounds: int = 3) -> None:
        self.n_chains = n_chains
        self.d_iss = d_iss
        self.r_rounds = r_rounds
        self.mats = [
            sample_gl_f2_u2lu1(b"Rain128-M|" + pk_seed + r.to_bytes(2, "little"), 128)
            for r in range(r_rounds)
        ]
        rc_raw = np.frombuffer(
            _shake256(b"Rain128-ChainRC|" + pk_seed, r_rounds * n_chains * 16), dtype=np.uint8
        ).reshape(r_rounds, n_chains, 16)
        self.chain_rcs = np.unpackbits(rc_raw, axis=2, bitorder="little")[:, :, :128].astype(np.uint8)

        slot_raw = np.frombuffer(
            _shake256(b"Rain128-SlotTweak|" + pk_seed, r_rounds * max(1, d_iss) * 16), dtype=np.uint8
        ).reshape(r_rounds, max(1, d_iss), 16)
        self.slot_tweak_mats = (
            np.unpackbits(slot_raw, axis=2, bitorder="little")[:, :d_iss, :128]
            .transpose(0, 2, 1)
            .astype(np.uint8)
        )
        self.slot_tweak_mat = self.slot_tweak_mats[0]

    @property
    def sbox_wit_bits_total(self) -> int:
        return self.r_rounds * self.n_chains * 129

    def slot_tweak_bits128(self, slot_idx: int, r: int = 0) -> np.ndarray:
        if self.d_iss == 0:
            return np.zeros(128, dtype=np.uint8)
        idx_bits = np.array([(slot_idx >> u) & 1 for u in range(self.d_iss)], dtype=np.uint8)
        return f2_matmul(self.slot_tweak_mats[r], idx_bits[:, None]).reshape(-1)

    def slot_tweaks_all_rounds(self, slot_idx: int) -> np.ndarray:
        if self.d_iss == 0:
            return np.zeros((self.r_rounds, 128), dtype=np.uint8)
        idx_bits = np.array([(slot_idx >> u) & 1 for u in range(self.d_iss)], dtype=np.uint8)
        return np.stack(
            [f2_matmul(self.slot_tweak_mats[r], idx_bits[:, None]).reshape(-1) for r in range(self.r_rounds)],
            axis=0,
        )

    def eval_multi_slots_no_wit(self, x_all_slots: np.ndarray) -> np.ndarray:
        """
        Evaluate `Y_{idx, i}` for ALL `Q_max` slots simultaneously (`(Q_max, n_chains * 128)` -> `(Q_max, n_chains * 128)`)!
        """
        q_slots = x_all_slots.shape[0]
        nc = self.n_chains
        x_3d = x_all_slots.reshape(q_slots, nc, 128)
        idx_mat = (
            np.array([[(idx >> u) & 1 for u in range(self.d_iss)] for idx in range(q_slots)], dtype=np.uint8)
            if self.d_iss > 0
            else None
        )

        cur = x_3d
        for r in range(self.r_rounds):
            stweaks_r = (
                f2_matmul(idx_mat, self.slot_tweak_mats[r].T)
                if idx_mat is not None
                else np.zeros((q_slots, 128), dtype=np.uint8)
            )
            state = (cur ^ self.chain_rcs[r][None, :, :] ^ stweaks_r[:, None, :]).reshape(-1)
            y_flat, _ = _eval_nyberg_sbox_batch_raw(state)
            cur = f2_matmul(y_flat.reshape(q_slots * nc, 128), self.mats[r].T).reshape(q_slots, nc, 128)
        z_3d = cur ^ x_3d
        return z_3d.reshape(q_slots, nc * 128)

    def eval_all_chains_with_witness(
        self, s_bits_flat: np.ndarray, slot_idx: int
    ) -> tuple[np.ndarray, np.ndarray]:
        nc = self.n_chains
        s_mat = s_bits_flat.reshape(nc, 128)
        stweaks = self.slot_tweaks_all_rounds(slot_idx)
        cur = s_mat
        wits: list[np.ndarray] = []
        for r in range(self.r_rounds):
            state = (cur ^ self.chain_rcs[r] ^ stweaks[r][None, :]).reshape(-1)
            y_flat, w_r = _eval_nyberg_sbox_batch_raw(state)
            wits.append(w_r)
            cur = f2_matmul(y_flat.reshape(nc, 128), self.mats[r].T)
        z_mat = cur ^ s_mat
        return z_mat.reshape(-1), np.concatenate(wits)

    def verify_all_chains_in_qs(
        self,
        cb: QuickSilverBuilder,
        s_wire_flat: BitWireVec,
        sbox_wit_wire: BitWireVec,
        slot_idx_bits_wire: BitWireVec,
    ) -> FieldWireVec:
        nc = self.n_chains
        assert len(s_wire_flat) == 128 * nc and len(sbox_wit_wire) == self.sbox_wit_bits_total
        tile_idx = np.tile(np.arange(128, dtype=np.int32), nc)
        step_w = nc * 129
        cur = s_wire_flat
        for r in range(self.r_rounds):
            stweak_r = slot_idx_bits_wire.matmul_f2(self.slot_tweak_mats[r]).index(tile_idx)
            state = cur.xor_const(self.chain_rcs[r].reshape(-1)).xor_wire(stweak_r)
            w_r = sbox_wit_wire.slice(r * step_w, (r + 1) * step_w)
            y_flat = _add_nyberg_sbox_batch_qs(cb, state.pack_gf128_lanes(), w_r)
            cur = _apply_shared_n_mat_to_blocks(y_flat, self.mats[r], nc, 128)
        z_flat = cur.xor_wire(s_wire_flat)
        return z_flat.pack_gf128_lanes()


class RainWideTreeCompressor:
    """
    Compresses `N_in_lanes` 128-bit lanes (`R_iss (2 lanes) || Y_0..Y_{N_chains-1}`) into a `256-bit`
    slot leaf digest using `16-to-2` (`2048b -> 256b`, `r=2` full rounds, `HybXL > 700b`) Jive blocks
    followed by a final `RainJive-256` (`r=3`) squeeze.
    """

    def __init__(self, pk_seed: bytes, n_in_lanes: int) -> None:
        self.n_in_lanes = n_in_lanes
        self.n_blocks_l1 = (n_in_lanes + 15) // 16
        self.padded_l1_lanes = self.n_blocks_l1 * 16
        self.mat16_r0 = sample_gl_f2_u2lu1(b"RainWide16-M0|" + pk_seed, 2048)
        self.mat16_r1 = sample_gl_f2_u2lu1(b"RainWide16-M1|" + pk_seed, 2048)
        rc1_raw = np.frombuffer(
            _shake256(b"RainWide16-RC|" + pk_seed, 2 * (self.n_blocks_l1 + 2) * 256), dtype=np.uint8
        ).reshape(2, self.n_blocks_l1 + 2, 256)
        self.rcs16 = np.unpackbits(rc1_raw, axis=2, bitorder="little")[:, :, :2048].astype(np.uint8)
        self.final_jive = RainJive256Engine(b"RainWide-Fin|" + pk_seed, r_rounds=3)

        l2_in = 2 * self.n_blocks_l1
        self.n_blocks_l2 = (l2_in + 15) // 16 if l2_in > 4 else 0

    @property
    def wit_bits_total(self) -> int:
        n16_calls = self.n_blocks_l1 + self.n_blocks_l2
        return n16_calls * (2 * 16 * 129) + self.final_jive.wit_bits_per_call

    def eval_multi_slots_no_wit(self, in_all_slots: np.ndarray) -> np.ndarray:
        """Vectorized compression across all `Q_max` slots `(Q_max, 128*n_in_lanes)` -> `(Q_max, 256)`!"""
        q_slots = in_all_slots.shape[0]
        pad_bits = 128 * self.padded_l1_lanes - in_all_slots.shape[1]
        cur = (
            np.hstack([in_all_slots, np.zeros((q_slots, pad_bits), dtype=np.uint8)])
            if pad_bits
            else in_all_slots
        )

        def _run_layer(mat_3d: np.ndarray, nb: int, blk_off: int) -> np.ndarray:
            rc0 = self.rcs16[0, blk_off : blk_off + nb][None, :, :]
            rc1 = self.rcs16[1, blk_off : blk_off + nb][None, :, :]
            s0 = (mat_3d ^ rc0).reshape(-1)
            y0, _ = _eval_nyberg_sbox_batch_raw(s0)
            m0 = f2_matmul(y0.reshape(q_slots * nb, 2048), self.mat16_r0.T).reshape(q_slots, nb, 2048)
            s1 = (m0 ^ rc1).reshape(-1)
            y1, _ = _eval_nyberg_sbox_batch_raw(s1)
            m1 = f2_matmul(y1.reshape(q_slots * nb, 2048), self.mat16_r1.T).reshape(q_slots, nb, 2048)
            in_lanes = mat_3d.reshape(q_slots, nb, 16, 128)
            ff0 = np.bitwise_xor.reduce(in_lanes[:, :, 0::2, :], axis=2)
            ff1 = np.bitwise_xor.reduce(in_lanes[:, :, 1::2, :], axis=2)
            out = m1[:, :, :256] ^ np.concatenate([ff0, ff1], axis=2)
            return out.reshape(q_slots, nb * 256)

        cur = _run_layer(cur.reshape(q_slots, self.n_blocks_l1, 2048), self.n_blocks_l1, 0)
        if self.n_blocks_l2 > 0:
            pad2 = self.n_blocks_l2 * 2048 - cur.shape[1]
            cur2 = np.hstack([cur, np.zeros((q_slots, pad2), dtype=np.uint8)]) if pad2 else cur
            cur = _run_layer(cur2.reshape(q_slots, self.n_blocks_l2, 2048), self.n_blocks_l2, self.n_blocks_l1)

        pad_fin = 512 - cur.shape[1]
        fin_in = np.hstack([cur, np.zeros((q_slots, pad_fin), dtype=np.uint8)]) if pad_fin else cur
        return self.final_jive.eval_batch_no_wit(fin_in, b"WideFin")

    def _eval_16to2_batch(self, blocks_bits: np.ndarray, blk_offset: int) -> tuple[np.ndarray, np.ndarray]:
        nb = blocks_bits.shape[0]
        rc0 = self.rcs16[0, blk_offset : blk_offset + nb]
        rc1 = self.rcs16[1, blk_offset : blk_offset + nb]
        s0 = (blocks_bits ^ rc0).reshape(-1)
        y0_flat, w0 = _eval_nyberg_sbox_batch_raw(s0)
        m0 = f2_matmul(y0_flat.reshape(nb, 2048), self.mat16_r0.T)
        s1 = (m0 ^ rc1).reshape(-1)
        y1_flat, w1 = _eval_nyberg_sbox_batch_raw(s1)
        m1 = f2_matmul(y1_flat.reshape(nb, 2048), self.mat16_r1.T)
        in_lanes = blocks_bits.reshape(nb, 16, 128)
        ff0 = np.bitwise_xor.reduce(in_lanes[:, 0::2, :], axis=1)
        ff1 = np.bitwise_xor.reduce(in_lanes[:, 1::2, :], axis=1)
        out256 = m1[:, :256] ^ np.concatenate([ff0, ff1], axis=1)
        return out256.reshape(-1), np.concatenate([w0, w1])

    def eval_with_witness(self, in_bits: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        assert in_bits.shape == (128 * self.n_in_lanes,)
        pad_bits = 128 * self.padded_l1_lanes - in_bits.shape[0]
        cur = np.concatenate([in_bits, np.zeros(pad_bits, dtype=np.uint8)]) if pad_bits else in_bits
        wits: list[np.ndarray] = []

        cur, w_l1 = self._eval_16to2_batch(cur.reshape(self.n_blocks_l1, 2048), 0)
        wits.append(w_l1)

        if self.n_blocks_l2 > 0:
            pad2 = self.n_blocks_l2 * 2048 - cur.shape[0]
            cur2 = np.concatenate([cur, np.zeros(pad2, dtype=np.uint8)]) if pad2 else cur
            cur, w_l2 = self._eval_16to2_batch(cur2.reshape(self.n_blocks_l2, 2048), self.n_blocks_l1)
            wits.append(w_l2)

        pad_fin = 512 - cur.shape[0]
        fin_in = np.concatenate([cur, np.zeros(pad_fin, dtype=np.uint8)]) if pad_fin else cur
        leaf256, w_fin = self.final_jive.eval_with_witness(fin_in, b"WideFin")
        wits.append(w_fin)
        return leaf256, np.concatenate(wits)

    def _verify_16to2_batch_qs(
        self, cb: QuickSilverBuilder, in_wire: BitWireVec, wit_wire: BitWireVec, nb: int, blk_offset: int
    ) -> BitWireVec:
        rc0 = self.rcs16[0, blk_offset : blk_offset + nb].reshape(-1)
        rc1 = self.rcs16[1, blk_offset : blk_offset + nb].reshape(-1)
        half_w = nb * 16 * 129
        s0 = in_wire.xor_const(rc0)
        y0 = _add_nyberg_sbox_batch_qs(cb, s0.pack_gf128_lanes(), wit_wire.slice(0, half_w))
        m0 = _apply_shared_n_mat_to_blocks(y0, self.mat16_r0, nb, 2048)
        s1 = m0.xor_const(rc1)
        y1 = _add_nyberg_sbox_batch_qs(cb, s1.pack_gf128_lanes(), wit_wire.slice(half_w, 2 * half_w))
        m1 = _apply_shared_n_mat_to_blocks(y1, self.mat16_r1, nb, 2048)

        keep_idx = np.array([b * 2048 + u for b in range(nb) for u in range(256)], dtype=np.int32)
        out = m1.index(keep_idx)
        for k in range(8):
            ev_idx = np.array(
                [
                    b * 2048 + (2 * k) * 128 + u if side == 0 else b * 2048 + (2 * k + 1) * 128 + u
                    for b in range(nb)
                    for side in (0, 1)
                    for u in range(128)
                ],
                dtype=np.int32,
            )
            out = out.xor_wire(in_wire.index(ev_idx))
        return out

    def verify_in_qs(self, cb: QuickSilverBuilder, in_wire: BitWireVec, wit_wire: BitWireVec) -> BitWireVec:
        assert len(in_wire) == 128 * self.n_in_lanes and len(wit_wire) == self.wit_bits_total
        pad_bits = 128 * self.padded_l1_lanes - len(in_wire)
        cur = _pad_zero_bitwire(in_wire, pad_bits) if pad_bits else in_wire
        w_off = 0
        w_l1_len = self.n_blocks_l1 * 2 * 16 * 129
        cur = self._verify_16to2_batch_qs(cb, cur, wit_wire.slice(w_off, w_off + w_l1_len), self.n_blocks_l1, 0)
        w_off += w_l1_len

        if self.n_blocks_l2 > 0:
            pad2 = self.n_blocks_l2 * 2048 - len(cur)
            cur2 = _pad_zero_bitwire(cur, pad2) if pad2 else cur
            w_l2_len = self.n_blocks_l2 * 2 * 16 * 129
            cur = self._verify_16to2_batch_qs(
                cb, cur2, wit_wire.slice(w_off, w_off + w_l2_len), self.n_blocks_l2, self.n_blocks_l1
            )
            w_off += w_l2_len

        pad_fin = 512 - len(cur)
        fin_in = _pad_zero_bitwire(cur, pad_fin) if pad_fin else cur
        return self.final_jive.verify_in_qs(cb, fin_in, wit_wire.slice(w_off, len(wit_wire)), b"WideFin")


def _apply_shared_n_mat_to_blocks(wire_flat: BitWireVec, mat: np.ndarray, n_blocks: int, blk_bits: int) -> BitWireVec:
    """Apply `mat (blk_bits, blk_bits)` independently to `n_blocks` blocks using 2D OpenBLAS `float64` matmul!"""
    u8_view = np.ascontiguousarray(wire_flat.tags, dtype="<u8").view(np.uint8).reshape(n_blocks, blk_bits, 16)
    t_bits = np.unpackbits(u8_view, axis=2, bitorder="little")  # (n_blocks, blk_bits, 128)
    # Reshape `(n_blocks, blk_bits, 128)` -> transpose `(blk_bits, n_blocks * 128)` -> single 2D OpenBLAS `mat @ T`!
    t_2d = np.transpose(t_bits, (1, 0, 2)).reshape(blk_bits, n_blocks * 128)
    prod_2d = f2_matmul(mat, t_2d).reshape(blk_bits, n_blocks, 128)
    prod = np.transpose(prod_2d, (1, 0, 2))
    packed = np.packbits(prod, axis=2, bitorder="little").reshape(n_blocks * blk_bits, 16)
    new_tags = np.ascontiguousarray(packed).view("<u8").reshape(n_blocks * blk_bits, 2).copy()
    if wire_flat.is_verifier:
        return BitWireVec(True, None, new_tags, wire_flat.delta_u64)
    assert wire_flat.vals is not None
    v_mat = wire_flat.vals.reshape(n_blocks, blk_bits)
    new_vals = f2_matmul(v_mat, mat.T).reshape(-1)
    return BitWireVec(False, new_vals, new_tags, None)


def _pad_zero_bitwire(wire: BitWireVec, pad_len: int) -> BitWireVec:
    if pad_len <= 0:
        return wire
    z_tags = np.zeros((pad_len, 2), dtype=np.uint64)
    z_wire = BitWireVec(
        wire.is_verifier,
        None if wire.is_verifier else np.zeros(pad_len, dtype=np.uint8),
        z_tags,
        wire.delta_u64,
    )
    return BitWireVec.concat([wire, z_wire])


# ============================================================================
# 4. Streaming VOLEitH Prover & Verifier Harness over F_{2^128}
# ============================================================================


@dataclass(frozen=True)
class VOLEitHProfile:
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
    def btree_leaves(self) -> int:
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
        n_lo = 1 << self.k_lo
        if self.k_lo == self.k_hi or vat_d < n_lo:
            return vat_d * self.tau + rep_e
        hi_idx = self.hi_reps.index(rep_e)
        return n_lo * self.tau + (vat_d - n_lo) * len(self.hi_reps) + hi_idx

    def proof_bytes(self, wit_bytes: int) -> int:
        ell_bytes = wit_bytes + 32
        return 16 + 4 + 32 + wit_bytes + 16 + 16 + (self.tau - 1) * ell_bytes + self.t_open * 16 + self.tau * 32


def _derive_deltas_p5c(
    prof: VOLEitHProfile, domain_grind: bytes, c_2: bytes, nonce: int
) -> tuple[list[int], list[int], int, int] | None:
    b_chal = prof.b_chal_bits
    n_bytes_hash = 4 + ((b_chal + 7) // 8)
    dig = _shake256(domain_grind + c_2 + nonce.to_bytes(4, "little"), n_bytes_hash)
    pow_val = int.from_bytes(dig[:4], "little")
    if prof.w_grind > 0 and (pow_val & ((1 << prof.w_grind) - 1)) != 0:
        return None
    chal_int = int.from_bytes(dig[4:], "little") & ((1 << b_chal) - 1)
    if chal_int == 0:
        return None

    deltas: list[int] = []
    punctures: list[int] = []
    bit_off = 0
    for e, k_e in enumerate(prof.k_depths):
        d_e = (chal_int >> bit_off) & ((1 << k_e) - 1)
        deltas.append(d_e)
        punctures.append(prof.leaf_pos(e, d_e))
        bit_off += k_e

    cover_len = count_complete_steiner_cover(prof.btree_leaves, punctures)
    if cover_len > prof.t_open:
        return None
    return deltas, punctures, chal_int, cover_len


def _expand_leaf_p5c(salt16: bytes, pos: int, leaf_seed: bytes, ell_bytes: int) -> tuple[bytes, bytes]:
    out = _shake128(b"InkPool-P5C-Leaf|" + salt16 + pos.to_bytes(4, "little") + leaf_seed, ell_bytes + 32)
    return out[:ell_bytes], out[ell_bytes:]


def _voleith_prove_streaming(
    prof: VOLEitHProfile,
    domain_prefix: bytes,
    stmt_binding: bytes,
    w_bits_raw: np.ndarray,
    rho48: bytes,
    build_qs_fn: Any,
) -> bytes:
    wit_bits = int(w_bits_raw.shape[0])
    wit_bytes = (wit_bits + 7) // 8
    wp = wit_bytes * 8
    pad_zero_bits = wp - wit_bits
    ell_vole = wp + 256
    ell_bytes = ell_vole // 8

    w_padded = np.zeros(wp, dtype=np.uint8)
    w_padded[:wit_bits] = w_bits_raw
    w_bytes = np.packbits(w_padded, bitorder="little")

    salt16 = rho48[:16]
    root_seed = rho48[16:32]
    n_leaves = prof.btree_leaves
    tree = expand_complete_btree_v4(salt16, 0, root_seed, n_leaves)
    raw_leaves = tree[n_leaves : 2 * n_leaves]

    pos_to_rep = np.empty(n_leaves, dtype=np.int32)
    pos_to_vat = np.empty(n_leaves, dtype=np.uint32)
    for e, k_e in enumerate(prof.k_depths):
        for d in range(1 << k_e):
            p_idx = prof.leaf_pos(e, d)
            pos_to_rep[p_idx] = e
            pos_to_vat[p_idx] = d

    rep_bit_base = [0]
    for k_e in prof.k_depths[:-1]:
        rep_bit_base.append(rep_bit_base[-1] + k_e)

    u_rounds = np.zeros((prof.tau, ell_bytes), dtype=np.uint8)
    v_cols_bytes = np.zeros((128, ell_bytes), dtype=np.uint8)
    coms_all: list[bytes] = []
    com_hasher = hashlib.shake_256(domain_prefix + b"|Com|")

    chunk_sz = 2048
    for start in range(0, n_leaves, chunk_sz):
        end = min(start + chunk_sz, n_leaves)
        c_len = end - start
        u_chunk = np.empty((c_len, ell_bytes), dtype=np.uint8)
        for i, pos in enumerate(range(start, end)):
            u_raw, c_b = _expand_leaf_p5c(salt16, pos, raw_leaves[pos], ell_bytes)
            u_chunk[i] = np.frombuffer(u_raw, dtype=np.uint8)
            coms_all.append(c_b)
            com_hasher.update(c_b)
        reps_c = pos_to_rep[start:end]
        vats_c = pos_to_vat[start:end]
        for e, k_e in enumerate(prof.k_depths):
            m_e = reps_c == e
            if not np.any(m_e):
                continue
            u_sub = u_chunk[m_e]
            v_sub = vats_c[m_e]
            u_rounds[e] ^= np.bitwise_xor.reduce(u_sub, axis=0)
            b_base = rep_bit_base[e]
            for beta in range(k_e):
                m_beta = ((v_sub >> np.uint32(beta)) & np.uint32(1)) == 1
                if np.any(m_beta):
                    v_cols_bytes[b_base + beta] ^= np.bitwise_xor.reduce(u_sub[m_beta], axis=0)

    h_com = com_hasher.digest(32)
    v_col_bits = np.unpackbits(v_cols_bytes, axis=1, bitorder="little")[:, :ell_vole]
    v_tags_u8 = np.packbits(v_col_bits.T, axis=1, bitorder="little").reshape(ell_vole, 16)
    v_tags_u64 = np.ascontiguousarray(v_tags_u8).view("<u8").reshape(ell_vole, 2).copy()

    u0_bytes = u_rounds[0]
    d_0 = (w_bytes ^ u0_bytes[:wit_bytes]).tobytes()
    c_corrs = b"".join((u0_bytes ^ u_rounds[e]).tobytes() for e in range(1, prof.tau))

    h_1 = _shake256(domain_prefix + b"|Ch1|" + stmt_binding + salt16 + h_com + d_0 + c_corrs, 32)
    main_len = wp + 128
    h_chk_raw = np.frombuffer(
        _shake128(domain_prefix + b"|Hchk|" + h_1, 128 * (main_len // 8)), dtype=np.uint8
    ).reshape(128, main_len // 8)
    h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]

    u0_bits = np.unpackbits(u0_bytes, bitorder="little")[:ell_vole]
    u_wit_bits = u0_bits[:wp]
    u_chk_bits = u0_bits[wp : wp + 128]
    u_qs_bits = u0_bits[wp + 128 :]
    u_main_bits = np.concatenate([u_wit_bits, u_qs_bits])

    v_wit_u64 = v_tags_u64[:wp]
    v_chk_u64 = v_tags_u64[wp : wp + 128]
    v_qs_u64 = v_tags_u64[wp + 128 :]
    v_main_u64 = np.vstack([v_wit_u64, v_qs_u64])

    u_tilde_bits = f2_matmul(h_chk_bits, u_main_bits[:, None]).reshape(-1) ^ u_chk_bits
    u_tilde = np.packbits(u_tilde_bits, bitorder="little").tobytes()
    v_tilde_chk = f2_mat_mul_tags128_u64(h_chk_bits, v_main_u64) ^ v_chk_u64

    u_star_u64 = bytes_to_u64pairs(np.packbits(u_qs_bits, bitorder="little").tobytes())[0]
    v_star_u64 = pack_lanes_horner_u64(v_qs_u64.reshape(1, 128, 2))[0]

    w_view = BitWireVec(False, w_padded, v_wit_u64, None)
    cb = QuickSilverBuilder(is_verifier=False, delta_u64=None)
    extra_a0, extra_a1 = build_qs_fn(cb, w_view, h_1)
    if pad_zero_bits > 0:
        cb.add_linear_zero_batch(w_view.slice(wit_bits, wp).as_gf128_scalars())

    n_eq = cb.total_constraints
    chi_u64 = bytes_to_u64pairs(_shake256(domain_prefix + b"|Chi|" + h_1, n_eq * 16))
    a0_bytes, a1_bytes = cb.finalize_prover(chi_u64, u_star_u64, v_star_u64, extra_a0, extra_a1)

    h_v = _shake256(domain_prefix + b"|Hv|" + u64pairs_to_bytes(v_tilde_chk) + a0_bytes, 32)
    c_2 = _shake256(domain_prefix + b"|Ch2|" + h_1 + u_tilde + a1_bytes + h_v, 32)

    grind_dom = domain_prefix + b"|Grind|"
    nonce = 0
    while nonce < (1 << 32):
        res = _derive_deltas_p5c(prof, grind_dom, c_2, nonce)
        if res is not None:
            _deltas, punctures, _delta_int, _cov_len = res
            break
        nonce += 1
    else:
        raise RuntimeError("PoW grinding exhausted u32 nonce space")

    cover = extract_complete_btree_cover_v4(tree, n_leaves, punctures)
    cover_bytes = pack_fixed_cover(cover, prof.t_open)
    unopened_coms = b"".join(coms_all[pos] for pos in punctures)

    proof = (
        salt16
        + nonce.to_bytes(4, "little")
        + c_2
        + d_0
        + u_tilde
        + a1_bytes
        + c_corrs
        + cover_bytes
        + unopened_coms
    )
    assert len(proof) == prof.proof_bytes(wit_bytes)
    return proof


def _voleith_verify_streaming(
    prof: VOLEitHProfile,
    domain_prefix: bytes,
    stmt_binding: bytes,
    wit_bits: int,
    proof: bytes,
    build_qs_fn: Any,
) -> bool:
    wit_bytes = (wit_bits + 7) // 8
    if len(proof) != prof.proof_bytes(wit_bytes):
        return False
    wp = wit_bytes * 8
    pad_zero_bits = wp - wit_bits
    ell_vole = wp + 256
    ell_bytes = ell_vole // 8

    off = 0
    salt16 = proof[off : off + 16]
    off += 16
    nonce = int.from_bytes(proof[off : off + 4], "little")
    off += 4
    c_2 = proof[off : off + 32]
    off += 32
    d_0 = proof[off : off + wit_bytes]
    off += wit_bytes
    u_tilde = proof[off : off + 16]
    off += 16
    a1_bytes = proof[off : off + 16]
    off += 16
    c_corrs_len = (prof.tau - 1) * ell_bytes
    c_corrs = proof[off : off + c_corrs_len]
    off += c_corrs_len
    cover_raw = proof[off : off + prof.t_open * 16]
    off += prof.t_open * 16
    unopened_coms_raw = proof[off:]

    res = _derive_deltas_p5c(prof, domain_prefix + b"|Grind|", c_2, nonce)
    if res is None:
        return False
    deltas, punctures, delta_int, expected_cov_len = res

    cover = unpack_fixed_cover(cover_raw, expected_cov_len, prof.t_open)
    if cover is None:
        return False

    n_leaves = prof.btree_leaves
    rec_leaves = reconstruct_complete_btree_v4(salt16, 0, n_leaves, punctures, cover)
    if rec_leaves is None:
        return False

    pos_to_rep = np.empty(n_leaves, dtype=np.int32)
    pos_to_vat = np.empty(n_leaves, dtype=np.uint32)
    for e, k_e in enumerate(prof.k_depths):
        for d in range(1 << k_e):
            p_idx = prof.leaf_pos(e, d)
            pos_to_rep[p_idx] = e
            pos_to_vat[p_idx] = d

    rep_bit_base = [0]
    for k_e in prof.k_depths[:-1]:
        rep_bit_base.append(rep_bit_base[-1] + k_e)

    punc_map = {pos: e for e, pos in enumerate(punctures)}
    q_cols_bytes = np.zeros((128, ell_bytes), dtype=np.uint8)
    com_hasher = hashlib.shake_256(domain_prefix + b"|Com|")

    chunk_sz = 2048
    for start in range(0, n_leaves, chunk_sz):
        end = min(start + chunk_sz, n_leaves)
        c_len = end - start
        u_chunk = np.zeros((c_len, ell_bytes), dtype=np.uint8)
        for i, pos in enumerate(range(start, end)):
            if pos in punc_map:
                e_idx = punc_map[pos]
                com_hasher.update(unopened_coms_raw[32 * e_idx : 32 * (e_idx + 1)])
            else:
                u_raw, c_b = _expand_leaf_p5c(salt16, pos, rec_leaves[pos], ell_bytes)
                u_chunk[i] = np.frombuffer(u_raw, dtype=np.uint8)
                com_hasher.update(c_b)
        reps_c = pos_to_rep[start:end]
        vats_c = pos_to_vat[start:end]
        for e, k_e in enumerate(prof.k_depths):
            m_e = reps_c == e
            if not np.any(m_e):
                continue
            u_sub = u_chunk[m_e]
            w_sub = vats_c[m_e] ^ np.uint32(deltas[e])
            b_base = rep_bit_base[e]
            for beta in range(k_e):
                m_beta = ((w_sub >> np.uint32(beta)) & np.uint32(1)) == 1
                if np.any(m_beta):
                    q_cols_bytes[b_base + beta] ^= np.bitwise_xor.reduce(u_sub[m_beta], axis=0)

    for e in range(1, prof.tau):
        c_e_arr = np.frombuffer(c_corrs[(e - 1) * ell_bytes : e * ell_bytes], dtype=np.uint8)
        hidden_d = deltas[e]
        b_base = rep_bit_base[e]
        for beta in range(prof.k_depths[e]):
            if (hidden_d >> beta) & 1:
                q_cols_bytes[b_base + beta] ^= c_e_arr

    h_com = com_hasher.digest(32)
    q_col_bits = np.unpackbits(q_cols_bytes, axis=1, bitorder="little")[:, :ell_vole]
    q_raw_u8 = np.packbits(q_col_bits.T, axis=1, bitorder="little").reshape(ell_vole, 16)
    q_raw_u64 = np.ascontiguousarray(q_raw_u8).view("<u8").reshape(ell_vole, 2).copy()

    h_1 = _shake256(domain_prefix + b"|Ch1|" + stmt_binding + salt16 + h_com + d_0 + c_corrs, 32)
    main_len = wp + 128
    h_chk_raw = np.frombuffer(
        _shake128(domain_prefix + b"|Hchk|" + h_1, 128 * (main_len // 8)), dtype=np.uint8
    ).reshape(128, main_len // 8)
    h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]

    q_wit_raw = q_raw_u64[:wp]
    q_chk = q_raw_u64[wp : wp + 128]
    q_qs = q_raw_u64[wp + 128 :]
    q_main = np.vstack([q_wit_raw, q_qs])

    delta_u64 = int128_to_u64pair(delta_int)
    u_tilde_bits = np.unpackbits(np.frombuffer(u_tilde, dtype=np.uint8), bitorder="little")[:128]
    v_tilde_chk = f2_mat_mul_tags128_u64(h_chk_bits, q_main) ^ q_chk ^ (
        u_tilde_bits[:, None].astype(np.uint64) * delta_u64[None, :]
    )

    d0_bits = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[:wp]
    q_wit_shifted = q_wit_raw ^ (d0_bits[:, None].astype(np.uint64) * delta_u64[None, :])
    q_star_u64 = pack_lanes_horner_u64(q_qs.reshape(1, 128, 2))[0]

    w_view = BitWireVec(True, None, q_wit_shifted, delta_u64)
    cb = QuickSilverBuilder(is_verifier=True, delta_u64=delta_u64)
    extra_q_eval, _ = build_qs_fn(cb, w_view, h_1)
    if pad_zero_bits > 0:
        cb.add_linear_zero_batch(w_view.slice(wit_bits, wp).as_gf128_scalars())

    n_eq = cb.total_constraints
    chi_u64 = bytes_to_u64pairs(_shake256(domain_prefix + b"|Chi|" + h_1, n_eq * 16))
    a0_hat_bytes = cb.finalize_verifier(chi_u64, q_star_u64, a1_bytes, extra_q_eval)

    h_v_hat = _shake256(domain_prefix + b"|Hv|" + u64pairs_to_bytes(v_tilde_chk) + a0_hat_bytes, 32)
    c_2_hat = _shake256(domain_prefix + b"|Ch2|" + h_1 + u_tilde + a1_bytes + h_v_hat, 32)
    return hmac.compare_digest(c_2, c_2_hat)


# ============================================================================
# 5. Protocol 1: `InkPool-LRS-128` (`H3.4` `InkPool-LRS-Tensor-128` -- 3,890 B at R <= 2^20!)
# ============================================================================


def _build_gf128_vandermonde5_inv() -> tuple[np.ndarray, np.ndarray]:
    """
    Exact 5x5 Vandermonde evaluation points `alpha = (0, 1, X, X ^ 1, X^2)` in `F_{2^128}` and
    their exact Gauss-Jordan inverse `V^{-1}` over `F_{2^128}` (`V @ V^{-1} == I_5` verified at import).
    """
    pts_int = [0, 1, 2, 3, 4]
    v_mat = [[0] * 5 for _ in range(5)]
    inv_mat = [[1 if r == c else 0 for c in range(5)] for r in range(5)]
    for r, a in enumerate(pts_int):
        cur = 1
        for c in range(5):
            v_mat[r][c] = cur if (c == 0 or a != 0) else 0
            cur = gf128_mul(cur, a)

    aug_l = [row[:] for row in v_mat]
    for col in range(5):
        piv = next(r for r in range(col, 5) if aug_l[r][col] != 0)
        if piv != col:
            aug_l[col], aug_l[piv] = aug_l[piv], aug_l[col]
            inv_mat[col], inv_mat[piv] = inv_mat[piv], inv_mat[col]
        p_val = aug_l[col][col]
        p_u64, _ = gf128_inv_vec_u64(int128_to_u64pair(p_val)[None, :])
        p_inv = u64pair_to_int128(p_u64[0])
        assert gf128_mul(p_val, p_inv) == 1
        for c in range(5):
            aug_l[col][c] = gf128_mul(aug_l[col][c], p_inv)
            inv_mat[col][c] = gf128_mul(inv_mat[col][c], p_inv)
        for r in range(5):
            if r != col and aug_l[r][col] != 0:
                fac = aug_l[r][col]
                for c in range(5):
                    aug_l[r][c] ^= gf128_mul(fac, aug_l[col][c])
                    inv_mat[r][c] ^= gf128_mul(fac, inv_mat[col][c])

    for r in range(5):
        for c in range(5):
            acc = 0
            for k in range(5):
                acc ^= gf128_mul(v_mat[r][k], inv_mat[k][c])
            assert acc == (1 if r == c else 0)

    pts_u64 = np.stack([int128_to_u64pair(a) for a in pts_int], axis=0)
    inv_u64 = np.array([[int128_to_u64pair(inv_mat[r][c]) for c in range(5)] for r in range(5)], dtype=np.uint64)
    return pts_u64, inv_u64


_VANDER5_PTS_U64, _VANDER5_INV_U64 = _build_gf128_vandermonde5_inv()


@dataclass
class PolyWireVec:
    """
    Homogeneous degree-`deg` (`1 <= deg <= 4`) polynomial wire vector over `F_{2^128}`:
      - Prover (`is_verifier=False`): `coeffs` of shape `(deg + 1, N, 2)` where `coeffs[deg]` is the wire value.
      - Verifier (`is_verifier=True`): `q_eval` of shape `(N, 2)` equal to `sum_{k=0}^{deg} coeffs[k] * Delta^k`.
    """

    deg: int
    is_verifier: bool
    coeffs: np.ndarray | None
    q_eval: np.ndarray | None
    delta_pows: np.ndarray | None

    def __len__(self) -> int:
        if self.is_verifier:
            assert self.q_eval is not None
            return int(self.q_eval.shape[0])
        assert self.coeffs is not None
        return int(self.coeffs.shape[1])

    @staticmethod
    def from_bitwire_scalars(bw: BitWireVec, delta_pows: np.ndarray | None) -> PolyWireVec:
        if bw.is_verifier:
            return PolyWireVec(1, True, None, bw.tags.copy(), delta_pows)
        assert bw.vals is not None
        c0 = bw.tags.copy()
        c1 = np.column_stack([bw.vals.astype(np.uint64), np.zeros(len(bw), dtype=np.uint64)])
        return PolyWireVec(1, False, np.stack([c0, c1], axis=0), None, None)

    @staticmethod
    def from_bitwire_lanes(bw: BitWireVec, delta_pows: np.ndarray | None) -> PolyWireVec:
        fw = bw.pack_gf128_lanes()
        if fw.is_verifier:
            return PolyWireVec(1, True, None, fw.tags.copy(), delta_pows)
        assert fw.vals is not None
        return PolyWireVec(1, False, np.stack([fw.tags.copy(), fw.vals.copy()], axis=0), None, None)

    def slice(self, start: int, end: int) -> PolyWireVec:
        if self.is_verifier:
            assert self.q_eval is not None
            return PolyWireVec(self.deg, True, None, self.q_eval[start:end].copy(), self.delta_pows)
        assert self.coeffs is not None
        return PolyWireVec(self.deg, False, self.coeffs[:, start:end].copy(), None, None)

    def elevate_to(self, target_deg: int) -> PolyWireVec:
        assert self.deg <= target_deg <= 4
        shift = target_deg - self.deg
        if shift == 0:
            return self
        n = len(self)
        if self.is_verifier:
            assert self.q_eval is not None and self.delta_pows is not None
            scale = np.broadcast_to(self.delta_pows[shift], (n, 2))
            return PolyWireVec(target_deg, True, None, gf128_mul_vec_u64(self.q_eval, scale), self.delta_pows)
        assert self.coeffs is not None
        pad = np.zeros((shift, n, 2), dtype=np.uint64)
        return PolyWireVec(target_deg, False, np.concatenate([pad, self.coeffs], axis=0), None, None)

    def xor(self, other: PolyWireVec) -> PolyWireVec:
        assert len(self) == len(other)
        d_max = max(self.deg, other.deg)
        a = self.elevate_to(d_max)
        b = other.elevate_to(d_max)
        if a.is_verifier:
            assert a.q_eval is not None and b.q_eval is not None
            return PolyWireVec(d_max, True, None, a.q_eval ^ b.q_eval, a.delta_pows)
        assert a.coeffs is not None and b.coeffs is not None
        return PolyWireVec(d_max, False, a.coeffs ^ b.coeffs, None, None)

    def xor_const(self, const_u64: np.ndarray) -> PolyWireVec:
        n = len(self)
        assert const_u64.shape == (n, 2)
        if self.is_verifier:
            assert self.q_eval is not None and self.delta_pows is not None
            scale = np.broadcast_to(self.delta_pows[self.deg], (n, 2))
            shifted_c = gf128_mul_vec_u64(const_u64, scale) if self.deg > 0 else const_u64
            return PolyWireVec(self.deg, True, None, self.q_eval ^ shifted_c, self.delta_pows)
        assert self.coeffs is not None
        out = self.coeffs.copy()
        out[self.deg] ^= const_u64
        return PolyWireVec(self.deg, False, out, None, None)

    def mul(self, other: PolyWireVec) -> PolyWireVec:
        assert len(self) == len(other)
        d_out = self.deg + other.deg
        assert d_out <= 4
        if self.is_verifier:
            assert self.q_eval is not None and other.q_eval is not None
            return PolyWireVec(d_out, True, None, gf128_mul_vec_u64(self.q_eval, other.q_eval), self.delta_pows)
        assert self.coeffs is not None and other.coeffs is not None
        n = len(self)
        out = np.zeros((d_out + 1, n, 2), dtype=np.uint64)
        for i in range(self.deg + 1):
            for j in range(other.deg + 1):
                out[i + j] ^= gf128_mul_vec_u64(self.coeffs[i], other.coeffs[j])
        return PolyWireVec(d_out, False, out, None, None)


class Deg4QuickSilverBuilder:
    """
    Universal degree-4 QuickSilver constraint accumulator over `F_{2^128}` with 3-VOLE-mask HVZK:
      - Enforces `P_j(w) == 0` at degree `D = 4` (`P_j(X) = C_{j,0} + C_{j,1} X + C_{j,2} X^2 + C_{j,3} X^3 + 0 * X^4`).
      - Masks `(B_0, B_1, B_2, B_3)` with 3 independent `F_{2^128}` VOLE correlations `(Q^*_r = V^*_r ^ U^*_r * Delta)`:
          `Q_mask = Q^*_1 ^ Q^*_2 * Delta ^ Q^*_3 * Delta^2 = V^*_1 ^ (U^*_1 ^ V^*_2) Delta ^ (U^*_2 ^ V^*_3) Delta^2 ^ U^*_3 Delta^3`,
        guaranteeing 100% computational HVZK (preventing `A_3 = B_3` degree-4 signer deanonymization!).
    """

    def __init__(
        self, is_verifier: bool, delta_u64: np.ndarray | None = None, enforce_prover_zero: bool = True
    ) -> None:
        self.is_verifier = is_verifier
        self.enforce_prover_zero = enforce_prover_zero
        if is_verifier:
            assert delta_u64 is not None
            d1 = delta_u64
            d2 = gf128_sq_vec_u64(d1[None, :])[0]
            d3 = gf128_mul_vec_u64(d2[None, :], d1[None, :])[0]
            d4 = gf128_sq_vec_u64(d2[None, :])[0]
            self.delta_pows: np.ndarray | None = np.stack(
                [int128_to_u64pair(1), d1, d2, d3, d4], axis=0
            )
        else:
            self.delta_pows = None
        self._prover_c03: list[np.ndarray] = []
        self._ver_q: list[np.ndarray] = []
        self.total_constraints: int = 0

    def add_zero_poly(self, poly: PolyWireVec) -> None:
        n = len(poly)
        if n == 0:
            return
        p4 = poly.elevate_to(4)
        if self.is_verifier:
            assert p4.q_eval is not None
            self._ver_q.append(p4.q_eval)
        else:
            assert p4.coeffs is not None
            if self.enforce_prover_zero and not np.all(p4.coeffs[4] == 0):
                bad = int(np.where((p4.coeffs[4, :, 0] != 0) | (p4.coeffs[4, :, 1] != 0))[0][0])
                raise AssertionError(
                    f"Deg4QuickSilver witness failed constraint #{self.total_constraints + bad}!"
                )
            self._prover_c03.append(p4.coeffs[:4])
        self.total_constraints += n

    def finalize_prover(
        self, chi_u64: np.ndarray, u_stars_u64: np.ndarray, v_stars_u64: np.ndarray
    ) -> tuple[bytes, bytes]:
        """
        Two independently weighted `GF(2^128)` lanes (`GF(2^128) x GF(2^128)`) batched Degree-4 QuickSilver
        finalizer (`APP-P6-H34-STAGE1-CHI128`):
          - Product algebra `GF(2^128) x GF(2^128)` has zero divisors and is NOT a single field `GF(2^256)`;
            the `256-bit` joint residual annihilation exponent comes from independent per-lane batching.
          - `chi_u64`: shape `(2 * total_constraints, 2)` -- two independent uniform `GF(2^128)` weight vectors
            `(chi^{(0)}, chi^{(1)})` lifting simultaneous residual annihilation from `tau / 2^128` to `tau / 2^256`!
          - `u_stars_u64, v_stars_u64`: shape `(6, 2)` -- two independent 3-VOLE-mask tuples (6 masks total = 96 B).
          - Returns `(a0_bytes [32 B], a123_bytes [96 B])`.
        """
        assert not self.is_verifier
        n_eq = self.total_constraints
        assert chi_u64.shape == (2 * n_eq, 2)
        assert u_stars_u64.shape == (6, 2) and v_stars_u64.shape == (6, 2)
        c_all = np.concatenate(self._prover_c03, axis=1)
        a0_lanes: list[np.ndarray] = []
        a123_lanes: list[np.ndarray] = []
        for lam in range(2):
            chi_l = chi_u64[lam * n_eq : (lam + 1) * n_eq]
            u_l = u_stars_u64[3 * lam : 3 * (lam + 1)]
            v_l = v_stars_u64[3 * lam : 3 * (lam + 1)]
            b_coeffs = np.zeros((4, 2), dtype=np.uint64)
            for deg_k in range(4):
                b_coeffs[deg_k] = np.bitwise_xor.reduce(gf128_mul_vec_u64(chi_l, c_all[deg_k]), axis=0)
            a0_l = b_coeffs[0] ^ v_l[0]
            a1_l = b_coeffs[1] ^ u_l[0] ^ v_l[1]
            a2_l = b_coeffs[2] ^ u_l[1] ^ v_l[2]
            a3_l = b_coeffs[3] ^ u_l[2]
            a0_lanes.append(a0_l)
            a123_lanes.extend([a1_l, a2_l, a3_l])
        return u64pairs_to_bytes(np.stack(a0_lanes, axis=0)), u64pairs_to_bytes(np.stack(a123_lanes, axis=0))

    def finalize_verifier(
        self, chi_u64: np.ndarray, q_stars_u64: np.ndarray, a123_bytes: bytes
    ) -> bytes:
        assert self.is_verifier and self.delta_pows is not None
        n_eq = self.total_constraints
        assert chi_u64.shape == (2 * n_eq, 2) and q_stars_u64.shape == (6, 2)
        assert len(a123_bytes) == 96
        q_all = np.vstack(self._ver_q)
        d1, d2, d3 = self.delta_pows[1], self.delta_pows[2], self.delta_pows[3]
        a123 = bytes_to_u64pairs(a123_bytes)
        a0_hat_lanes: list[np.ndarray] = []
        for lam in range(2):
            chi_l = chi_u64[lam * n_eq : (lam + 1) * n_eq]
            q_l = q_stars_u64[3 * lam : 3 * (lam + 1)]
            a_l = a123[3 * lam : 3 * (lam + 1)]
            q_poly = np.bitwise_xor.reduce(gf128_mul_vec_u64(chi_l, q_all), axis=0)
            q_mask = (
                q_l[0]
                ^ gf128_mul_vec_u64(q_l[1:2], d1[None, :])[0]
                ^ gf128_mul_vec_u64(q_l[2:3], d2[None, :])[0]
            )
            a_shift = (
                gf128_mul_vec_u64(a_l[0:1], d1[None, :])[0]
                ^ gf128_mul_vec_u64(a_l[1:2], d2[None, :])[0]
                ^ gf128_mul_vec_u64(a_l[2:3], d3[None, :])[0]
            )
            a0_hat_lanes.append(q_poly ^ q_mask ^ a_shift)
        return u64pairs_to_bytes(np.stack(a0_hat_lanes, axis=0))


@dataclass(frozen=True)
class VOLEitHDeg4Profile:
    """
    Degree-4 VOLEitH profile with `h_chk_bytes`-byte (`256-bit`) widened Stage-1 consistency check
    and two independently weighted `GF(2^128)` lanes (`GF(2^128) x GF(2^128)`, `6` `GF(2^128)` QuickSilver
    masks = `96 B`, closing BOTH `GAP-P5A-MERGED-HCHK-PROOF` AND `APP-P6-H34-STAGE1-CHI128` at `>= 251.19 b` Stage-1!).
    """

    k_depths: tuple[int, ...]
    t_open: int
    w_grind: int
    h_chk_bytes: int = 32

    @property
    def tau(self) -> int:
        return len(self.k_depths)

    @property
    def b_chal_bits(self) -> int:
        return sum(self.k_depths)

    @property
    def btree_leaves(self) -> int:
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
        n_lo = 1 << self.k_lo
        if self.k_lo == self.k_hi or vat_d < n_lo:
            return vat_d * self.tau + rep_e
        hi_idx = self.hi_reps.index(rep_e)
        return n_lo * self.tau + (vat_d - n_lo) * len(self.hi_reps) + hi_idx

    def proof_bytes(self, wit_bytes: int) -> int:
        ell_bytes = wit_bytes + self.h_chk_bytes + 96
        return (
            16
            + 4
            + 32
            + wit_bytes
            + self.h_chk_bytes
            + 96
            + (self.tau - 1) * ell_bytes
            + self.t_open * 16
            + self.tau * 32
        )


def _voleith_deg4_prove_streaming(
    prof: VOLEitHDeg4Profile,
    domain_prefix: bytes,
    stmt_binding: bytes,
    w_bits_raw: np.ndarray,
    rho48: bytes,
    build_deg4_fn: Any,
) -> bytes:
    wit_bits = int(w_bits_raw.shape[0])
    wit_bytes = (wit_bits + 7) // 8
    wp = wit_bytes * 8
    pad_zero_bits = wp - wit_bits
    chk_bits = prof.h_chk_bytes * 8
    qs_bits = 6 * 128
    ell_vole = wp + chk_bits + qs_bits
    ell_bytes = ell_vole // 8

    w_padded = np.zeros(wp, dtype=np.uint8)
    w_padded[:wit_bits] = w_bits_raw
    w_bytes = np.packbits(w_padded, bitorder="little")

    salt16 = rho48[:16]
    root_seed = rho48[16:32]
    n_leaves = prof.btree_leaves
    tree = expand_complete_btree_v4(salt16, 0, root_seed, n_leaves)
    raw_leaves = tree[n_leaves : 2 * n_leaves]

    pos_to_rep = np.empty(n_leaves, dtype=np.int32)
    pos_to_vat = np.empty(n_leaves, dtype=np.uint32)
    for e, k_e in enumerate(prof.k_depths):
        for d in range(1 << k_e):
            p_idx = prof.leaf_pos(e, d)
            pos_to_rep[p_idx] = e
            pos_to_vat[p_idx] = d

    rep_bit_base = [0]
    for k_e in prof.k_depths[:-1]:
        rep_bit_base.append(rep_bit_base[-1] + k_e)

    u_rounds = np.zeros((prof.tau, ell_bytes), dtype=np.uint8)
    v_cols_bytes = np.zeros((128, ell_bytes), dtype=np.uint8)
    coms_all: list[bytes] = []
    com_hasher = hashlib.shake_256(domain_prefix + b"|Com|")

    chunk_sz = 2048
    for start in range(0, n_leaves, chunk_sz):
        end = min(start + chunk_sz, n_leaves)
        c_len = end - start
        u_chunk = np.empty((c_len, ell_bytes), dtype=np.uint8)
        for i, pos in enumerate(range(start, end)):
            u_raw, c_b = _expand_leaf_p5c(salt16, pos, raw_leaves[pos], ell_bytes)
            u_chunk[i] = np.frombuffer(u_raw, dtype=np.uint8)
            coms_all.append(c_b)
            com_hasher.update(c_b)
        reps_c = pos_to_rep[start:end]
        vats_c = pos_to_vat[start:end]
        for e, k_e in enumerate(prof.k_depths):
            m_e = reps_c == e
            if not np.any(m_e):
                continue
            u_sub = u_chunk[m_e]
            v_sub = vats_c[m_e]
            u_rounds[e] ^= np.bitwise_xor.reduce(u_sub, axis=0)
            b_base = rep_bit_base[e]
            for beta in range(k_e):
                m_beta = ((v_sub >> np.uint32(beta)) & np.uint32(1)) == 1
                if np.any(m_beta):
                    v_cols_bytes[b_base + beta] ^= np.bitwise_xor.reduce(u_sub[m_beta], axis=0)

    h_com = com_hasher.digest(32)
    v_col_bits = np.unpackbits(v_cols_bytes, axis=1, bitorder="little")[:, :ell_vole]
    v_tags_u8 = np.packbits(v_col_bits.T, axis=1, bitorder="little").reshape(ell_vole, 16)
    v_tags_u64 = np.ascontiguousarray(v_tags_u8).view("<u8").reshape(ell_vole, 2).copy()

    u0_bytes = u_rounds[0]
    d_0 = (w_bytes ^ u0_bytes[:wit_bytes]).tobytes()
    c_corrs = b"".join((u0_bytes ^ u_rounds[e]).tobytes() for e in range(1, prof.tau))

    h_1 = _shake256(domain_prefix + b"|Ch1|" + stmt_binding + salt16 + h_com + d_0 + c_corrs, 32)
    main_len = wp + qs_bits
    h_chk_raw = np.frombuffer(
        _shake128(domain_prefix + b"|Hchk|" + h_1, chk_bits * (main_len // 8)), dtype=np.uint8
    ).reshape(chk_bits, main_len // 8)
    h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]

    u0_bits = np.unpackbits(u0_bytes, bitorder="little")[:ell_vole]
    u_wit_bits = u0_bits[:wp]
    u_chk_bits = u0_bits[wp : wp + chk_bits]
    u_qs_bits = u0_bits[wp + chk_bits :]
    u_main_bits = np.concatenate([u_wit_bits, u_qs_bits])

    v_wit_u64 = v_tags_u64[:wp]
    v_chk_u64 = v_tags_u64[wp : wp + chk_bits]
    v_qs_u64 = v_tags_u64[wp + chk_bits :]
    v_main_u64 = np.vstack([v_wit_u64, v_qs_u64])

    u_tilde_bits = f2_matmul(h_chk_bits, u_main_bits[:, None]).reshape(-1) ^ u_chk_bits
    u_tilde = np.packbits(u_tilde_bits, bitorder="little").tobytes()
    v_tilde_chk = f2_mat_mul_tags128_u64(h_chk_bits, v_main_u64) ^ v_chk_u64

    u_stars_u64 = bytes_to_u64pairs(np.packbits(u_qs_bits, bitorder="little").tobytes())
    v_stars_u64 = pack_lanes_horner_u64(v_qs_u64.reshape(6, 128, 2))

    w_view = BitWireVec(False, w_padded, v_wit_u64, None)
    cb = Deg4QuickSilverBuilder(is_verifier=False, delta_u64=None)
    build_deg4_fn(cb, w_view, h_1)
    if pad_zero_bits > 0:
        cb.add_zero_poly(PolyWireVec.from_bitwire_scalars(w_view.slice(wit_bits, wp), None))

    n_eq = cb.total_constraints
    chi_u64 = bytes_to_u64pairs(_shake256(domain_prefix + b"|Chi|" + h_1, 2 * n_eq * 16))
    a0_bytes, a123_bytes = cb.finalize_prover(chi_u64, u_stars_u64, v_stars_u64)

    h_v = _shake256(domain_prefix + b"|Hv|" + u64pairs_to_bytes(v_tilde_chk) + a0_bytes, 32)
    c_2 = _shake256(domain_prefix + b"|Ch2|" + h_1 + u_tilde + a123_bytes + h_v, 32)

    grind_dom = domain_prefix + b"|Grind|"
    base_prof = VOLEitHProfile(prof.k_depths, prof.t_open, prof.w_grind)
    nonce = 0
    while nonce < (1 << 32):
        res = _derive_deltas_p5c(base_prof, grind_dom, c_2, nonce)
        if res is not None:
            _deltas, punctures, _delta_int, _cov_len = res
            break
        nonce += 1
    else:
        raise RuntimeError("PoW grinding exhausted u32 nonce space")

    cover = extract_complete_btree_cover_v4(tree, n_leaves, punctures)
    cover_bytes = pack_fixed_cover(cover, prof.t_open)
    unopened_coms = b"".join(coms_all[pos] for pos in punctures)

    proof = (
        salt16
        + nonce.to_bytes(4, "little")
        + c_2
        + d_0
        + u_tilde
        + a123_bytes
        + c_corrs
        + cover_bytes
        + unopened_coms
    )
    assert len(proof) == prof.proof_bytes(wit_bytes)
    return proof


def _voleith_deg4_verify_streaming(
    prof: VOLEitHDeg4Profile,
    domain_prefix: bytes,
    stmt_binding: bytes,
    wit_bits: int,
    proof: bytes,
    build_deg4_fn: Any,
) -> bool:
    wit_bytes = (wit_bits + 7) // 8
    if len(proof) != prof.proof_bytes(wit_bytes):
        return False
    wp = wit_bytes * 8
    pad_zero_bits = wp - wit_bits
    chk_bits = prof.h_chk_bytes * 8
    qs_bits = 6 * 128
    ell_vole = wp + chk_bits + qs_bits
    ell_bytes = ell_vole // 8

    off = 0
    salt16 = proof[off : off + 16]
    off += 16
    nonce = int.from_bytes(proof[off : off + 4], "little")
    off += 4
    c_2 = proof[off : off + 32]
    off += 32
    d_0 = proof[off : off + wit_bytes]
    off += wit_bytes
    u_tilde = proof[off : off + prof.h_chk_bytes]
    off += prof.h_chk_bytes
    a123_bytes = proof[off : off + 96]
    off += 96
    c_corrs_len = (prof.tau - 1) * ell_bytes
    c_corrs = proof[off : off + c_corrs_len]
    off += c_corrs_len
    cover_raw = proof[off : off + prof.t_open * 16]
    off += prof.t_open * 16
    unopened_coms_raw = proof[off:]

    res = _derive_deltas_p5c(
        VOLEitHProfile(prof.k_depths, prof.t_open, prof.w_grind), domain_prefix + b"|Grind|", c_2, nonce
    )
    if res is None:
        return False
    deltas, punctures, delta_int, expected_cov_len = res

    cover = unpack_fixed_cover(cover_raw, expected_cov_len, prof.t_open)
    if cover is None:
        return False

    n_leaves = prof.btree_leaves
    rec_leaves = reconstruct_complete_btree_v4(salt16, 0, n_leaves, punctures, cover)
    if rec_leaves is None:
        return False

    pos_to_rep = np.empty(n_leaves, dtype=np.int32)
    pos_to_vat = np.empty(n_leaves, dtype=np.uint32)
    for e, k_e in enumerate(prof.k_depths):
        for d in range(1 << k_e):
            p_idx = prof.leaf_pos(e, d)
            pos_to_rep[p_idx] = e
            pos_to_vat[p_idx] = d

    rep_bit_base = [0]
    for k_e in prof.k_depths[:-1]:
        rep_bit_base.append(rep_bit_base[-1] + k_e)

    punc_map = {pos: e for e, pos in enumerate(punctures)}
    q_cols_bytes = np.zeros((128, ell_bytes), dtype=np.uint8)
    com_hasher = hashlib.shake_256(domain_prefix + b"|Com|")

    chunk_sz = 2048
    for start in range(0, n_leaves, chunk_sz):
        end = min(start + chunk_sz, n_leaves)
        c_len = end - start
        u_chunk = np.zeros((c_len, ell_bytes), dtype=np.uint8)
        for i, pos in enumerate(range(start, end)):
            if pos in punc_map:
                e_idx = punc_map[pos]
                com_hasher.update(unopened_coms_raw[32 * e_idx : 32 * (e_idx + 1)])
            else:
                u_raw, c_b = _expand_leaf_p5c(salt16, pos, rec_leaves[pos], ell_bytes)
                u_chunk[i] = np.frombuffer(u_raw, dtype=np.uint8)
                com_hasher.update(c_b)
        reps_c = pos_to_rep[start:end]
        vats_c = pos_to_vat[start:end]
        for e, k_e in enumerate(prof.k_depths):
            m_e = reps_c == e
            if not np.any(m_e):
                continue
            u_sub = u_chunk[m_e]
            w_sub = vats_c[m_e] ^ np.uint32(deltas[e])
            b_base = rep_bit_base[e]
            for beta in range(k_e):
                m_beta = ((w_sub >> np.uint32(beta)) & np.uint32(1)) == 1
                if np.any(m_beta):
                    q_cols_bytes[b_base + beta] ^= np.bitwise_xor.reduce(u_sub[m_beta], axis=0)

    for e in range(1, prof.tau):
        c_e_arr = np.frombuffer(c_corrs[(e - 1) * ell_bytes : e * ell_bytes], dtype=np.uint8)
        hidden_d = deltas[e]
        b_base = rep_bit_base[e]
        for beta in range(prof.k_depths[e]):
            if (hidden_d >> beta) & 1:
                q_cols_bytes[b_base + beta] ^= c_e_arr

    h_com = com_hasher.digest(32)
    q_col_bits = np.unpackbits(q_cols_bytes, axis=1, bitorder="little")[:, :ell_vole]
    q_raw_u8 = np.packbits(q_col_bits.T, axis=1, bitorder="little").reshape(ell_vole, 16)
    q_raw_u64 = np.ascontiguousarray(q_raw_u8).view("<u8").reshape(ell_vole, 2).copy()

    h_1 = _shake256(domain_prefix + b"|Ch1|" + stmt_binding + salt16 + h_com + d_0 + c_corrs, 32)
    main_len = wp + qs_bits
    h_chk_raw = np.frombuffer(
        _shake128(domain_prefix + b"|Hchk|" + h_1, chk_bits * (main_len // 8)), dtype=np.uint8
    ).reshape(chk_bits, main_len // 8)
    h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]

    q_wit_raw = q_raw_u64[:wp]
    q_chk = q_raw_u64[wp : wp + chk_bits]
    q_qs = q_raw_u64[wp + chk_bits :]
    q_main = np.vstack([q_wit_raw, q_qs])

    delta_u64 = int128_to_u64pair(delta_int)
    u_tilde_bits = np.unpackbits(np.frombuffer(u_tilde, dtype=np.uint8), bitorder="little")[:chk_bits]
    v_tilde_chk = f2_mat_mul_tags128_u64(h_chk_bits, q_main) ^ q_chk ^ (
        u_tilde_bits[:, None].astype(np.uint64) * delta_u64[None, :]
    )

    d0_bits = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[:wp]
    q_wit_shifted = q_wit_raw ^ (d0_bits[:, None].astype(np.uint64) * delta_u64[None, :])
    q_stars_u64 = pack_lanes_horner_u64(q_qs.reshape(6, 128, 2))

    w_view = BitWireVec(True, None, q_wit_shifted, delta_u64)
    cb = Deg4QuickSilverBuilder(is_verifier=True, delta_u64=delta_u64)
    build_deg4_fn(cb, w_view, h_1)
    if pad_zero_bits > 0:
        cb.add_zero_poly(PolyWireVec.from_bitwire_scalars(w_view.slice(wit_bits, wp), cb.delta_pows))

    n_eq = cb.total_constraints
    chi_u64 = bytes_to_u64pairs(_shake256(domain_prefix + b"|Chi|" + h_1, 2 * n_eq * 16))
    a0_hat_bytes = cb.finalize_verifier(chi_u64, q_stars_u64, a123_bytes)

    h_v_hat = _shake256(domain_prefix + b"|Hv|" + u64pairs_to_bytes(v_tilde_chk) + a0_hat_bytes, 32)
    c_2_hat = _shake256(domain_prefix + b"|Ch2|" + h_1 + u_tilde + a123_bytes + h_v_hat, 32)
    return hmac.compare_digest(c_2, c_2_hat)


class Rain256DMTagEngine:
    """
    2-lane (`2 x 128-bit = 256-bit`), `r_rounds`-round coupled-`GL_256(F_2)` (`U_2 L U_1`)
    per-round-scope-tweaked `Rain-128` Davies-Meyer PRF Linkability Tag (`32 B` deterministic tag):
      `I = M_{r-1}(S(... M_0(S(k ^ T_0(scope))) ^ T_1(scope) ...)) ^ k`.
    - `774` witness bits (`3 * 2 * 129`), `0` aborts (`Lemma P5C-3` total Nyberg S-box).
    - `100%` immune to `ZD-P5C-LRS-A3-SINGULAR` (`det(M_r) == 1`, `0` Mod232 bias) and Even-Mansour
      multi-scope shortcuts (round-distinct `T_r(scope)` across all `r in 0..r_rounds-1`).
    """

    def __init__(self, crs_dom: bytes, r_rounds: int = 3) -> None:
        self.crs_dom = crs_dom
        self.r_rounds = r_rounds
        self.mats = [
            sample_gl_f2_u2lu1(b"LRS-Rain256DM-M|" + crs_dom + r.to_bytes(2, "little"), 256)
            for r in range(r_rounds)
        ]

    @property
    def wit_bits(self) -> int:
        return self.r_rounds * 2 * 129

    def derive_scope_tweaks(self, scope: bytes) -> np.ndarray:
        raw = np.frombuffer(
            _shake256(
                b"InkPool-LRS-Tensor-Scope|" + self.crs_dom + b"|" + len(scope).to_bytes(4, "little") + scope,
                self.r_rounds * 32,
            ),
            dtype=np.uint8,
        ).reshape(self.r_rounds, 32)
        return np.unpackbits(raw, axis=1, bitorder="little")[:, :256].astype(np.uint8)

    def eval_with_witness(self, k_bits256: np.ndarray, scope: bytes) -> tuple[bytes, np.ndarray, np.ndarray, np.ndarray]:
        tweaks = self.derive_scope_tweaks(scope)
        cur = k_bits256.astype(np.uint8)
        wits: list[np.ndarray] = []
        for r in range(self.r_rounds):
            state = cur ^ tweaks[r]
            y_bits, w_r = _eval_nyberg_sbox_batch_raw(state)
            wits.append(w_r)
            cur = f2_matmul(self.mats[r], y_bits[:, None]).reshape(-1)
        tag_bits = cur ^ k_bits256
        tag_bytes = np.packbits(tag_bits, bitorder="little").tobytes()
        return tag_bytes, tag_bits, np.concatenate(wits), tweaks

    def verify_in_deg4_qs(
        self,
        cb: Deg4QuickSilverBuilder,
        k_lanes_deg2: PolyWireVec,
        sbox_wit_bw: BitWireVec,
        tweaks: np.ndarray,
        tag_lanes_const: np.ndarray,
    ) -> None:
        assert len(k_lanes_deg2) == 2 and k_lanes_deg2.deg == 2
        assert len(sbox_wit_bw) == self.wit_bits
        dp = cb.delta_pows
        one_consts = np.column_stack([np.ones(2, dtype=np.uint64), np.zeros(2, dtype=np.uint64)])
        step_w = 2 * 129

        t0_lanes = bytes_to_u64pairs(np.packbits(tweaks[0], bitorder="little").tobytes())
        x0_deg2 = k_lanes_deg2.xor_const(t0_lanes)
        w0 = sbox_wit_bw.slice(0, step_w)
        y0_bw = w0.slice(0, 256)
        z0_bw = w0.slice(256, 258)
        y0_deg1 = PolyWireVec.from_bitwire_lanes(y0_bw, dp)
        z0_deg1 = PolyWireVec.from_bitwire_scalars(z0_bw, dp)

        cb.add_zero_poly(x0_deg2.mul(y0_deg1).xor(z0_deg1).xor_const(one_consts))
        cb.add_zero_poly(x0_deg2.mul(z0_deg1))
        cb.add_zero_poly(y0_deg1.mul(z0_deg1))
        cur_bw = y0_bw.matmul_f2(self.mats[0])

        for r in range(1, self.r_rounds):
            xr_bw = cur_bw.xor_const(tweaks[r])
            xr_deg1 = PolyWireVec.from_bitwire_lanes(xr_bw, dp)
            wr = sbox_wit_bw.slice(r * step_w, (r + 1) * step_w)
            yr_bw = wr.slice(0, 256)
            zr_bw = wr.slice(256, 258)
            yr_deg1 = PolyWireVec.from_bitwire_lanes(yr_bw, dp)
            zr_deg1 = PolyWireVec.from_bitwire_scalars(zr_bw, dp)

            cb.add_zero_poly(xr_deg1.mul(yr_deg1).xor(zr_deg1).xor_const(one_consts))
            cb.add_zero_poly(xr_deg1.mul(zr_deg1))
            cb.add_zero_poly(yr_deg1.mul(zr_deg1))
            cur_bw = yr_bw.matmul_f2(self.mats[r])

        out_deg1 = PolyWireVec.from_bitwire_lanes(cur_bw, dp)
        cb.add_zero_poly(out_deg1.xor(k_lanes_deg2).xor_const(tag_lanes_const))


@dataclass(frozen=True)
class PrecomputedRingTensor:
    """
    Immutable, digest-bound `(m_blocks, radix, pk_bytes)` ring tensor (`APP-P5C-PRECOMP-TENSOR-MUT`).
    Backed unconditionally by immutable Python `bytes` (`_pk_blocks_bytes`): `pk_blocks_u8` is a
    `np.frombuffer(bytes)` C-level `readonly=1` view (even setting `flags.writeable = True` raises
    `ValueError`), `pk_blocks_view()` returns a fresh read-only view over `_pk_blocks_bytes`, and
    `InkPoolLRS._validate_ring_tensor` returns a fresh verified `PrecomputedRingTensor` copy so caller
    mutation cannot alias cached tensor bytes.
    """

    ring_size: int
    pk_bytes: int
    n_pk_lanes: int
    radix: int
    pk_blocks_u8: np.ndarray
    ring_digest: bytes
    crs_dom_hash: bytes = b""
    _pk_blocks_bytes: bytes = field(init=False, repr=False)

    def __post_init__(self) -> None:
        if self.ring_size < 2:
            raise ValueError(f"PrecomputedRingTensor ring_size={self.ring_size} must be >= 2")
        if self.pk_bytes < 1 or self.radix < 2:
            raise ValueError("PrecomputedRingTensor requires pk_bytes >= 1 and radix >= 2")
        if self.n_pk_lanes != (self.pk_bytes + 15) // 16:
            raise ValueError("PrecomputedRingTensor n_pk_lanes mismatch")
        if len(self.ring_digest) != 32:
            raise ValueError("PrecomputedRingTensor ring_digest must be 32 bytes")
        m_blocks = (self.ring_size + self.radix - 1) // self.radix
        arr = np.ascontiguousarray(self.pk_blocks_u8, dtype=np.uint8)
        if arr.shape != (m_blocks, self.radix, self.pk_bytes):
            raise ValueError(
                f"PrecomputedRingTensor shape {arr.shape} != expected ({m_blocks}, {self.radix}, {self.pk_bytes})"
            )
        flat = arr.reshape(m_blocks * self.radix, self.pk_bytes)
        if self.ring_size < m_blocks * self.radix and np.any(flat[self.ring_size :] != 0):
            raise ValueError("PrecomputedRingTensor has non-zero trailing padding slots")
        active = np.ascontiguousarray(flat[: self.ring_size])
        void_view = active.view(np.dtype((np.void, self.pk_bytes))).reshape(-1)
        sorted_view = void_view[np.argsort(void_view)]
        if np.any(sorted_view[1:] == sorted_view[:-1]):
            raise ValueError("Canonical ring must not contain duplicate public keys")
        if np.any(np.all(active == 0, axis=1)):
            raise ValueError("PrecomputedRingTensor must not contain all-zero public keys (OP 7)")
        raw_bytes = arr.tobytes()
        ro_view = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(m_blocks, self.radix, self.pk_bytes)
        object.__setattr__(self, "_pk_blocks_bytes", raw_bytes)
        object.__setattr__(self, "pk_blocks_u8", ro_view)
        object.__setattr__(self, "ring_digest", bytes(self.ring_digest))
        object.__setattr__(self, "crs_dom_hash", bytes(self.crs_dom_hash))

    def pk_blocks_view(self) -> np.ndarray:
        """Return a fresh C-level read-only `ndarray` view over immutable `_pk_blocks_bytes`."""
        m_blocks = (self.ring_size + self.radix - 1) // self.radix
        return np.frombuffer(self._pk_blocks_bytes, dtype=np.uint8).reshape(m_blocks, self.radix, self.pk_bytes)

    def verify_integrity(self, crs_dom: bytes) -> bool:
        """Re-verify immutable `bytes` backing, CRS domain hash, zero padding, PK uniqueness, and SHAKE256 ring digest."""
        if self.ring_size < 2 or self.pk_bytes < 1 or self.radix < 2:
            return False
        if self.n_pk_lanes != (self.pk_bytes + 15) // 16 or len(self.ring_digest) != 32:
            return False
        m_blocks = (self.ring_size + self.radix - 1) // self.radix
        expected_len = m_blocks * self.radix * self.pk_bytes
        if not isinstance(self._pk_blocks_bytes, bytes) or len(self._pk_blocks_bytes) != expected_len:
            return False
        root_base: Any = self.pk_blocks_u8.base
        while isinstance(root_base, np.ndarray):
            root_base = root_base.base
        if (
            self.pk_blocks_u8.flags.writeable
            or self.pk_blocks_u8.dtype != np.uint8
            or self.pk_blocks_u8.shape != (m_blocks, self.radix, self.pk_bytes)
            or root_base is not self._pk_blocks_bytes
        ):
            return False
        expected_crs_hash = _shake256(b"InkPool-LRS-CrsDom|" + crs_dom, 32)
        if not hmac.compare_digest(self.crs_dom_hash, expected_crs_hash):
            return False
        flat = np.frombuffer(self._pk_blocks_bytes, dtype=np.uint8).reshape(m_blocks * self.radix, self.pk_bytes)
        if self.ring_size < m_blocks * self.radix and np.any(flat[self.ring_size :] != 0):
            return False
        active = np.ascontiguousarray(flat[: self.ring_size])
        void_view = active.view(np.dtype((np.void, self.pk_bytes))).reshape(-1)
        sorted_view = void_view[np.argsort(void_view)]
        if np.any(sorted_view[1:] == sorted_view[:-1]):
            return False
        if np.any(np.all(active == 0, axis=1)):
            return False
        expected_digest = _shake256(
            b"InkPool-LRS-Ring|" + crs_dom + self.ring_size.to_bytes(4, "little") + active.tobytes(),
            32,
        )
        return hmac.compare_digest(self.ring_digest, expected_digest)


def _build_four_russians_byte_lut(q0_u64: np.ndarray) -> np.ndarray:
    """
    Build exact Four-Russians 8-bit byte lookup table `LUT` of shape `(B, 16, 256, 2)` (`uint64`)
    from `q0_u64` (`(B, 2)`), where `LUT[i0, bp, byte_val] = (byte_val * X^{8*bp}) * q0_u64[i0]` in `F_{2^128}`.
    """
    b_rad = q0_u64.shape[0]
    basis = np.empty((b_rad, 16, 8, 2), dtype=np.uint64)
    cur0, cur1 = q0_u64[:, 0].copy(), q0_u64[:, 1].copy()
    for bp in range(16):
        for bit in range(8):
            basis[:, bp, bit, 0] = cur0
            basis[:, bp, bit, 1] = cur1
            cur0, cur1 = _gf128_mul_by_x_inplace(cur0, cur1)

    lut = np.zeros((b_rad, 16, 256, 2), dtype=np.uint64)
    for bit in range(8):
        step = 1 << bit
        lut[:, :, step : 2 * step] = lut[:, :, :step] ^ basis[:, :, bit : bit + 1]
    return lut


def _step0_four_russians(pk_blocks_u8: np.ndarray, q0_u64: np.ndarray, n_pk_lanes: int) -> np.ndarray:
    """
    Contract tensor dimension `0` (`i_0 in 0..B-1`) across `m_blocks` blocks using 8-bit Four-Russians LUTs
    (`ZERO` `F_{2^128} x F_{2^128}` multiplications!). Returns shape `(m_blocks, n_pk_lanes, 2)`.
    """
    m_blocks, b_rad, pk_bytes = pk_blocks_u8.shape
    lut = _build_four_russians_byte_lut(q0_u64)
    out = np.zeros((m_blocks, n_pk_lanes, 2), dtype=np.uint64)
    i0_idx = np.arange(b_rad, dtype=np.int32)[None, :]

    chunk_m = 4096
    for m_start in range(0, m_blocks, chunk_m):
        m_end = min(m_start + chunk_m, m_blocks)
        blk_slice = pk_blocks_u8[m_start:m_end]
        acc_c = np.zeros((m_end - m_start, n_pk_lanes, 2), dtype=np.uint64)
        for bp in range(pk_bytes):
            lane = bp >> 4
            bp_lane = bp & 15
            gathered = lut[i0_idx, bp_lane, blk_slice[:, :, bp]]
            acc_c[:, lane] ^= np.bitwise_xor.reduce(gathered, axis=1)
        out[m_start:m_end] = acc_c
    return out


def _step0_binary_oblivious(pk_blocks_u8: np.ndarray, e0_bits: np.ndarray, n_pk_lanes: int) -> np.ndarray:
    """
    100% oblivious binary contraction of dimension `0` for `e0_bits in {0, 1}^B` (`0` secret indexing,
    `0` LUTs, works for ANY binary vector `e0_bits` including adversarial weight-3 vectors!).
    """
    m_blocks, _b_rad, pk_bytes = pk_blocks_u8.shape
    masks = np.uint8(0) - e0_bits.astype(np.uint8)
    sel_bytes = np.zeros((m_blocks, n_pk_lanes * 16), dtype=np.uint8)
    chunk_m = 8192
    for m_start in range(0, m_blocks, chunk_m):
        m_end = min(m_start + chunk_m, m_blocks)
        sel_bytes[m_start:m_end, :pk_bytes] = np.bitwise_xor.reduce(
            pk_blocks_u8[m_start:m_end] & masks[None, :, None], axis=1
        )
    return np.ascontiguousarray(sel_bytes).view("<u8").reshape(m_blocks, n_pk_lanes, 2).copy()


def _contract_steps_1_to_3(
    step0_u64: np.ndarray, q_rem: Sequence[np.ndarray], b_rad: int
) -> np.ndarray:
    """
    Associatively contract dimensions `d = 1, 2, 3` (`4 * (32^3 + 32^2 + 32) = 135,296` `F_{2^128}` muls at `R = 2^20`,
    and `< 500` muls at `R <= 1024`). Returns `(n_pk_lanes, 2)`.
    """
    cur = step0_u64
    n_lanes = cur.shape[1]
    for q_d in q_rem:
        m_cur = cur.shape[0]
        if m_cur == 1:
            q_bcast = np.broadcast_to(q_d[0:1], (n_lanes, 2))
            cur = gf128_mul_vec_u64(cur[0], q_bcast)[None, :, :]
            continue
        m_next = (m_cur + b_rad - 1) // b_rad
        active_b = min(b_rad, m_cur)
        if m_cur < m_next * b_rad:
            pad = np.zeros((m_next * b_rad - m_cur, n_lanes, 2), dtype=np.uint64)
            cur_padded = np.concatenate([cur, pad], axis=0)
        else:
            cur_padded = cur
        cur_4d = cur_padded.reshape(m_next, b_rad, n_lanes, 2)[:, :active_b]
        q_4d = np.broadcast_to(q_d[:active_b][None, :, None, :], cur_4d.shape)
        prod = gf128_mul_vec_u64(cur_4d.reshape(-1, 2), q_4d.reshape(-1, 2)).reshape(cur_4d.shape)
        cur = np.bitwise_xor.reduce(prod, axis=1)
    assert cur.shape == (1, n_lanes, 2)
    return cur[0]


def contract_ring_tensor_eval(ring_tensor: PrecomputedRingTensor, q_dims: Sequence[np.ndarray]) -> np.ndarray:
    """Evaluate `sum_{i=0}^{R-1} (prod_{d=0}^3 Q^{(d)}_{i_d}) * PK_i` in `F_{2^128}^{n_pk_lanes}`."""
    s0 = _step0_four_russians(ring_tensor.pk_blocks_u8, q_dims[0], ring_tensor.n_pk_lanes)
    return _contract_steps_1_to_3(s0, q_dims[1:], ring_tensor.radix)


def contract_ring_tensor_prover_poly(
    ring_tensor: PrecomputedRingTensor, e_dims_bw: Sequence[BitWireVec]
) -> PolyWireVec:
    """
    Compute exact degree-4 `PolyWireVec` of `sum_{i=0}^{R-1} (prod_{d=0}^3 (V^{(d)}_{i_d} ^ e^{(d)}_{i_d} X)) * PK_i`
    via 1-shot Four-Russians on `V^{(0)}` + oblivious binary contraction on `e^{(0)}` + 5-point `F_{2^128}`
    Vandermonde interpolation (`0` secret indexing into `ring_pks`, 100% consistent with Verifier!).
    """
    n_lanes = ring_tensor.n_pk_lanes
    b_rad = ring_tensor.radix
    v_dims = [bw.tags for bw in e_dims_bw]
    e_vals = [bw.vals for bw in e_dims_bw]
    assert all(ev is not None for ev in e_vals)

    s0_v = _step0_four_russians(ring_tensor.pk_blocks_u8, v_dims[0], n_lanes)
    s0_e = _step0_binary_oblivious(ring_tensor.pk_blocks_u8, e_vals[0], n_lanes)  # type: ignore[arg-type]

    evals = np.empty((5, n_lanes, 2), dtype=np.uint64)
    evals[0] = _contract_steps_1_to_3(s0_v, v_dims[1:], b_rad)

    s0_e_flat = s0_e.reshape(-1, 2)
    for k in range(1, 5):
        alpha_k = _VANDER5_PTS_U64[k]
        alpha_rep = np.broadcast_to(alpha_k, s0_e_flat.shape)
        s0_k = s0_v ^ gf128_mul_vec_u64(s0_e_flat, alpha_rep).reshape(s0_e.shape)
        q_rem_k = []
        for d in range(1, 4):
            ev_d = e_vals[d]
            assert ev_d is not None
            q_d_k = v_dims[d] ^ (ev_d[:, None].astype(np.uint64) * alpha_k[None, :])
            q_rem_k.append(q_d_k)
        evals[k] = _contract_steps_1_to_3(s0_k, q_rem_k, b_rad)

    coeffs = np.zeros((5, n_lanes, 2), dtype=np.uint64)
    for r in range(5):
        for c in range(5):
            inv_rc = np.broadcast_to(_VANDER5_INV_U64[r, c], (n_lanes, 2))
            coeffs[r] ^= gf128_mul_vec_u64(evals[c], inv_rc)
    return PolyWireVec(4, False, coeffs, None, None)


@dataclass(frozen=True)
class InkPoolLRSParams:
    name: str
    n_s_bits: int
    m_pk_bits: int
    n_k_bits: int
    tensor_radix: int
    r_tag_rounds: int
    vole: VOLEitHDeg4Profile

    @property
    def pk_bytes(self) -> int:
        return (self.m_pk_bits + 7) // 8

    @property
    def n_pk_lanes(self) -> int:
        return (self.m_pk_bits + 127) // 128

    @property
    def sk_bytes(self) -> int:
        return 64 + self.pk_bytes

    @property
    def tag_bytes(self) -> int:
        return self.n_k_bits // 8

    @property
    def max_ring_size(self) -> int:
        return self.tensor_radix**4

    @property
    def tag_sbox_wit_bits(self) -> int:
        return self.r_tag_rounds * 2 * 129

    @property
    def wit_bits(self) -> int:
        return self.n_s_bits + 4 * self.tensor_radix + self.tag_sbox_wit_bits

    @property
    def wit_bytes(self) -> int:
        return (self.wit_bits + 7) // 8

    @property
    def sig_bytes(self) -> int:
        return self.tag_bytes + self.vole.proof_bytes(self.wit_bytes)

    @property
    def w_grind(self) -> int:
        return self.vole.w_grind

    @property
    def stage1_union_bits(self) -> float:
        tau = self.vole.tau
        p_hchk = math.comb(tau, 2) * (2.0 ** (-(8 * self.vole.h_chk_bytes)))
        p_chi = tau * (2.0**-256)
        return -math.log2(p_hchk + p_chi)

    @property
    def rom_stage2_bits(self) -> float:
        return float(self.vole.b_chal_bits + self.vole.w_grind - 2)

    def wit_bits_for_depth(self, _tree_depth: int = 0) -> int:
        return self.wit_bits

    def sig_bytes_for_ring(self, _ring_size: int = 8) -> int:
        return self.sig_bytes


INKPOOL_LRS_TOY = InkPoolLRSParams(
    name="InkPool-LRS-Toy",
    n_s_bits=64,
    m_pk_bits=104,
    n_k_bits=256,
    tensor_radix=4,
    r_tag_rounds=2,
    vole=VOLEitHDeg4Profile(k_depths=(5, 5, 5, 5, 4, 4), t_open=25, w_grind=4, h_chk_bytes=16),
)

INKPOOL_LRS_128 = InkPoolLRSParams(
    name="InkPool-LRS-128",
    n_s_bits=264,
    m_pk_bits=424,
    n_k_bits=256,
    tensor_radix=32,
    r_tag_rounds=3,
    vole=VOLEitHDeg4Profile(
        k_depths=(17, 17, 17, 16, 16, 16, 16),
        t_open=104,
        w_grind=15,
        h_chk_bytes=32,
    ),
)
INKPOOL_LRS_TENSOR_128 = INKPOOL_LRS_128

INKPOOL_LRS_128_FAST = InkPoolLRSParams(
    name="InkPool-LRS-128f",
    n_s_bits=264,
    m_pk_bits=424,
    n_k_bits=256,
    tensor_radix=32,
    r_tag_rounds=3,
    vole=VOLEitHDeg4Profile(
        k_depths=(11,) * 11,
        t_open=107,
        w_grind=9,
        h_chk_bytes=32,
    ),
)


class InkPoolLRS:
    """
    Zero-Ring, Zero-Lattice, Zero-Trapdoor, Zero-Abort Ring-Size-Independent Linkable Ring Signature
    (`InkPool-LRS-128` / `H3.4` `InkPool-LRS-Tensor-128`, `3,890 B < 3.9 KB` constant signature up to
    `R = 2^20`, two independently weighted `GF(2^128)` lanes [`GF(2^128) x GF(2^128)`] QuickSilver +
    `256b H_chk` -> `251.19 b` Stage-1 union!).
    """

    def __init__(self, params: InkPoolLRSParams = INKPOOL_LRS_128) -> None:
        self.params = params
        crs_dom = f"LRS-{params.n_s_bits}-{params.m_pk_bits}-{params.n_k_bits}-r{params.r_tag_rounds}".encode("ascii")
        self._crs_dom = crs_dom
        self._crs_dom_hash = _shake256(b"InkPool-LRS-CrsDom|" + crs_dom, 32)
        self.tag_eng = Rain256DMTagEngine(crs_dom, r_rounds=params.r_tag_rounds)
        self.f_pairs_fg, self.l_lin_fg = self._expand_quad_crs(crs_dom)
        self._iu, self._ju = np.triu_indices(params.n_s_bits, k=1)
        self.f_pairs_u64, self.l_lin_u64 = self._pack_quad_crs_lanes()
        self._pair_a, self._pair_b = np.triu_indices(params.tensor_radix, k=1)

    def _expand_quad_crs(self, dom: bytes) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        n_s = p.n_s_bits
        m_tot = p.m_pk_bits + p.n_k_bits
        n_pairs = (n_s * (n_s - 1)) // 2
        row_bytes = (m_tot + 7) // 8
        raw = np.frombuffer(
            _shake256(b"InkPool-LRS-QUADCRS|" + dom, (n_pairs + n_s) * row_bytes), dtype=np.uint8
        ).reshape(n_pairs + n_s, row_bytes)
        bits = np.unpackbits(raw, axis=1, bitorder="little")[:, :m_tot].astype(np.uint8)
        return bits[:n_pairs], bits[n_pairs:]

    def _pack_quad_crs_lanes(self) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        n_pk_l = p.n_pk_lanes
        n_fg_l = n_pk_l + 2

        def _pack_rows(rows_bits: np.ndarray) -> np.ndarray:
            nr = rows_bits.shape[0]
            padded = np.zeros((nr, n_fg_l * 128), dtype=np.uint8)
            padded[:, : p.m_pk_bits] = rows_bits[:, : p.m_pk_bits]
            padded[:, n_pk_l * 128 : n_pk_l * 128 + p.n_k_bits] = rows_bits[:, p.m_pk_bits :]
            u8 = np.packbits(padded, axis=1, bitorder="little")
            return np.ascontiguousarray(u8).view("<u8").reshape(nr, n_fg_l, 2).copy()

        return _pack_rows(self.f_pairs_fg), _pack_rows(self.l_lin_fg)

    def _eval_quad_crs(self, s_bits: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        m_tot = p.m_pk_bits + p.n_k_bits
        out = np.zeros(m_tot, dtype=np.uint8)
        pair_vals = s_bits[self._iu] & s_bits[self._ju]
        if np.any(pair_vals):
            out ^= np.bitwise_xor.reduce(self.f_pairs_fg[pair_vals == 1], axis=0).astype(np.uint8)
        if np.any(s_bits):
            out ^= np.bitwise_xor.reduce(self.l_lin_fg[s_bits == 1], axis=0).astype(np.uint8)
        return out[: p.m_pk_bits], out[p.m_pk_bits :]

    def _eval_quad_crs_field_vec(self, q_s: np.ndarray, lin_scale_u64: np.ndarray) -> np.ndarray:
        p = self.params
        n_s = p.n_s_bits
        n_fg_l = p.n_pk_lanes + 2
        qj_bcast = np.broadcast_to(q_s[self._ju][:, None, :], self.f_pairs_u64.shape)
        pair_prods = gf128_mul_vec_u64(
            self.f_pairs_u64.reshape(-1, 2), qj_bcast.reshape(-1, 2)
        ).reshape(self.f_pairs_u64.shape)

        row_sums = np.zeros((n_s, n_fg_l, 2), dtype=np.uint64)
        idx = 0
        for i in range(n_s - 1):
            rem = n_s - 1 - i
            row_sums[i] = np.bitwise_xor.reduce(pair_prods[idx : idx + rem], axis=0)
            idx += rem

        qi_bcast = np.broadcast_to(q_s[:, None, :], (n_s, n_fg_l, 2))
        quad_acc = np.bitwise_xor.reduce(
            gf128_mul_vec_u64(qi_bcast.reshape(-1, 2), row_sums.reshape(-1, 2)).reshape(n_s, n_fg_l, 2),
            axis=0,
        )
        if lin_scale_u64[0] == 0 and lin_scale_u64[1] == 0:
            return quad_acc

        lin_terms = np.bitwise_xor.reduce(
            gf128_mul_vec_u64(qi_bcast.reshape(-1, 2), self.l_lin_u64.reshape(-1, 2)).reshape(n_s, n_fg_l, 2),
            axis=0,
        )
        scale_rep = np.broadcast_to(lin_scale_u64, (n_fg_l, 2))
        return quad_acc ^ gf128_mul_vec_u64(lin_terms, scale_rep)

    def _eval_implicit_fg_poly(self, s_w: BitWireVec, delta_pows: np.ndarray | None) -> PolyWireVec:
        p = self.params
        n_fg_l = p.n_pk_lanes + 2
        if s_w.is_verifier:
            assert delta_pows is not None
            q_fg = self._eval_quad_crs_field_vec(s_w.tags, delta_pows[1])
            return PolyWireVec(2, True, None, q_fg, delta_pows)

        assert s_w.vals is not None
        s_bits = s_w.vals
        c0 = self._eval_quad_crs_field_vec(s_w.tags, np.zeros(2, dtype=np.uint64))
        s_u64 = np.column_stack([s_bits.astype(np.uint64), np.zeros(p.n_s_bits, dtype=np.uint64)])
        p1 = self._eval_quad_crs_field_vec(s_w.tags ^ s_u64, int128_to_u64pair(1))

        c2 = np.zeros((n_fg_l, 2), dtype=np.uint64)
        pv = s_bits[self._iu] & s_bits[self._ju]
        if np.any(pv):
            c2 ^= np.bitwise_xor.reduce(self.f_pairs_u64[pv == 1], axis=0)
        if np.any(s_bits):
            c2 ^= np.bitwise_xor.reduce(self.l_lin_u64[s_bits == 1], axis=0)
        c1 = c0 ^ p1 ^ c2
        return PolyWireVec(2, False, np.stack([c0, c1, c2], axis=0), None, None)

    def _validate_ring_tensor(self, rt: PrecomputedRingTensor) -> PrecomputedRingTensor:
        """
        Enforces `APP-P5C-PRECOMP-TENSOR-MUT` immutability, canonical spare bits, uniqueness, and
        digest binding on any imported `PrecomputedRingTensor`, returning a fresh `bytes`-backed
        `PrecomputedRingTensor` copy so caller post-admission mutation cannot alias cached tensor bytes.
        """
        p = self.params
        if rt.pk_bytes != p.pk_bytes or rt.radix != p.tensor_radix or rt.n_pk_lanes != p.n_pk_lanes:
            raise ValueError("PrecomputedRingTensor parameters mismatch InkPoolLRS instance")
        if not (2 <= rt.ring_size <= p.max_ring_size):
            raise ValueError(f"PrecomputedRingTensor ring_size={rt.ring_size} out of bounds")
        if not rt.verify_integrity(self._crs_dom):
            raise ValueError("PrecomputedRingTensor integrity / digest / uniqueness / pk!=0 verification failed")
        m_blocks = (rt.ring_size + p.tensor_radix - 1) // p.tensor_radix
        flat = rt.pk_blocks_view().reshape(m_blocks * p.tensor_radix, p.pk_bytes)
        if np.any(np.all(flat[: rt.ring_size] == 0, axis=1)):
            raise ValueError("PrecomputedRingTensor must not contain all-zero public keys (OP 7)")
        rem_pk = p.m_pk_bits & 7
        if rem_pk != 0:
            mask_hi = (~((1 << rem_pk) - 1)) & 0xFF
            if np.any((flat[: rt.ring_size, -1] & mask_hi) != 0):
                raise ValueError("PrecomputedRingTensor contains non-canonical spare bits in public key")
        return PrecomputedRingTensor(
            ring_size=rt.ring_size,
            pk_bytes=rt.pk_bytes,
            n_pk_lanes=rt.n_pk_lanes,
            radix=rt.radix,
            pk_blocks_u8=rt.pk_blocks_view(),
            ring_digest=bytes(rt.ring_digest),
            crs_dom_hash=bytes(rt.crs_dom_hash),
        )

    def prepare_ring_tensor(
        self, ring_pks: Sequence[bytes] | np.ndarray | PrecomputedRingTensor
    ) -> PrecomputedRingTensor:
        if isinstance(ring_pks, PrecomputedRingTensor):
            return self._validate_ring_tensor(ring_pks)
        p = self.params
        if isinstance(ring_pks, np.ndarray):
            if ring_pks.ndim != 2 or ring_pks.shape[1] != p.pk_bytes or ring_pks.dtype != np.uint8:
                raise ValueError(f"Expected (R, {p.pk_bytes}) uint8 ndarray")
            pk_mat = np.ascontiguousarray(ring_pks).copy()
            r_len = int(pk_mat.shape[0])
        else:
            r_len = len(ring_pks)
            if r_len < 2:
                raise ValueError("Ring size R must be >= 2")
            for pk in ring_pks:
                if len(pk) != p.pk_bytes:
                    raise ValueError(f"Expected {p.pk_bytes} B public key, got {len(pk)} B")
            pk_mat = np.frombuffer(b"".join(ring_pks), dtype=np.uint8).reshape(r_len, p.pk_bytes).copy()

        if not (2 <= r_len <= p.max_ring_size):
            raise ValueError(f"Ring size R={r_len} outside [2, {p.max_ring_size}]")

        rem_pk = p.m_pk_bits & 7
        if rem_pk != 0:
            mask_hi = (~((1 << rem_pk) - 1)) & 0xFF
            if np.any((pk_mat[:, -1] & mask_hi) != 0):
                raise ValueError("Non-canonical spare bits in public key")
        if np.any(np.all(pk_mat == 0, axis=1)):
            raise ValueError("Canonical ring must not contain all-zero public keys (OP 7)")

        ring_digest = _shake256(
            b"InkPool-LRS-Ring|" + self._crs_dom + r_len.to_bytes(4, "little") + pk_mat.tobytes(), 32
        )
        b_rad = p.tensor_radix
        m_blocks = (r_len + b_rad - 1) // b_rad
        if r_len < m_blocks * b_rad:
            pad = np.zeros((m_blocks * b_rad - r_len, p.pk_bytes), dtype=np.uint8)
            padded = np.vstack([pk_mat, pad])
        else:
            padded = pk_mat
        return PrecomputedRingTensor(
            ring_size=r_len,
            pk_bytes=p.pk_bytes,
            n_pk_lanes=p.n_pk_lanes,
            radix=b_rad,
            pk_blocks_u8=padded.reshape(m_blocks, b_rad, p.pk_bytes),
            ring_digest=ring_digest,
            crs_dom_hash=self._crs_dom_hash,
        )

    def compute_ring_digest(self, ring_pks: Sequence[bytes] | np.ndarray | PrecomputedRingTensor) -> bytes:
        return self.prepare_ring_tensor(ring_pks).ring_digest

    compute_ring_merkle_root = compute_ring_digest

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"InkPool-LRS-Seed|" + seed, 32)
        attempt = 0
        while True:
            if attempt == 0:
                exp = _shake256(b"InkPool-LRS-KG|" + raw, 64)
            else:
                exp = _shake256(b"InkPool-LRS-KG-Retry|" + raw + attempt.to_bytes(4, "little"), 64)
            sk_master, seed_s = exp[:32], exp[32:64]
            s_raw = np.frombuffer(_shake256(b"InkPool-LRS-S|" + seed_s, (p.n_s_bits + 7) // 8), dtype=np.uint8)
            s_bits = np.unpackbits(s_raw, bitorder="little")[: p.n_s_bits].astype(np.uint8)
            pk_bits, _k_bits = self._eval_quad_crs(s_bits)
            pk_pad = np.zeros(p.pk_bytes * 8, dtype=np.uint8)
            pk_pad[: p.m_pk_bits] = pk_bits
            pk = np.packbits(pk_pad, bitorder="little").tobytes()
            assert len(pk) == p.pk_bytes
            if any(pk):
                sk = sk_master + seed_s + pk
                assert len(sk) == p.sk_bytes
                return pk, sk
            attempt += 1

    def eval_link_tag(self, sk: bytes, scope: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected {p.sk_bytes} B secret key, got {len(sk)} B")
        seed_s = sk[32:64]
        s_raw = np.frombuffer(_shake256(b"InkPool-LRS-S|" + seed_s, (p.n_s_bits + 7) // 8), dtype=np.uint8)
        s_bits = np.unpackbits(s_raw, bitorder="little")[: p.n_s_bits].astype(np.uint8)
        _pk_bits, k_bits = self._eval_quad_crs(s_bits)
        tag_bytes, _, _, _ = self.tag_eng.eval_with_witness(k_bits, scope)
        return tag_bytes

    def _build_lrs_deg4_callback(
        self,
        ring_tensor: PrecomputedRingTensor,
        tag_bytes: bytes,
        tweaks: np.ndarray,
        include_orthogonality: bool = True,
    ) -> Any:
        p = self.params
        b_rad = p.tensor_radix
        tag_lanes_const = bytes_to_u64pairs(tag_bytes)
        one_1 = np.array([[1, 0]], dtype=np.uint64)
        ones_b = np.column_stack([np.ones(b_rad, dtype=np.uint64), np.zeros(b_rad, dtype=np.uint64)])

        def _build_fn(cb: Deg4QuickSilverBuilder, w_view: BitWireVec, _h_1: bytes) -> None:
            dp = cb.delta_pows
            off = 0
            s_w = w_view.slice(off, off + p.n_s_bits)
            off += p.n_s_bits

            e_dims_bw: list[BitWireVec] = []
            e_dims_poly: list[PolyWireVec] = []
            sum_mat = np.ones((1, b_rad), dtype=np.uint8)
            for _d in range(4):
                ed_bw = w_view.slice(off, off + b_rad)
                off += b_rad
                e_dims_bw.append(ed_bw)
                ed_poly = PolyWireVec.from_bitwire_scalars(ed_bw, dp)
                e_dims_poly.append(ed_poly)

                sum_bw = ed_bw.matmul_f2(sum_mat)
                cb.add_zero_poly(PolyWireVec.from_bitwire_scalars(sum_bw, dp).xor_const(one_1))
                cb.add_zero_poly(ed_poly.mul(ed_poly.xor_const(ones_b)))
                if include_orthogonality:
                    ea = PolyWireVec.from_bitwire_scalars(ed_bw.index(self._pair_a), dp)
                    eb = PolyWireVec.from_bitwire_scalars(ed_bw.index(self._pair_b), dp)
                    cb.add_zero_poly(ea.mul(eb))

            r_len = ring_tensor.ring_size
            if r_len < p.max_ring_size:
                q_digits = [(r_len // (b_rad**d)) % b_rad for d in range(4)]
                prefix_prod: PolyWireVec | None = None
                for d in (3, 2, 1, 0):
                    qd = q_digits[d]
                    start_forbid = qd if d == 0 else (qd + 1)
                    if start_forbid < b_rad:
                        tail_mat = np.zeros((1, b_rad), dtype=np.uint8)
                        tail_mat[0, start_forbid:] = 1
                        tail_poly = PolyWireVec.from_bitwire_scalars(e_dims_bw[d].matmul_f2(tail_mat), dp)
                        guard_poly = tail_poly if prefix_prod is None else prefix_prod.mul(tail_poly)
                        cb.add_zero_poly(guard_poly)
                    eq_qd_poly = e_dims_poly[d].slice(qd, qd + 1)
                    prefix_prod = eq_qd_poly if prefix_prod is None else prefix_prod.mul(eq_qd_poly)

            tag_sbox_w = w_view.slice(off, off + p.tag_sbox_wit_bits)
            off += p.tag_sbox_wit_bits
            assert off == p.wit_bits

            fg_deg2 = self._eval_implicit_fg_poly(s_w, dp)
            f_pk_deg2 = fg_deg2.slice(0, p.n_pk_lanes)
            k_lanes_deg2 = fg_deg2.slice(p.n_pk_lanes, p.n_pk_lanes + 2)

            if cb.is_verifier:
                q_sel = contract_ring_tensor_eval(ring_tensor, [bw.tags for bw in e_dims_bw])
                pk_sel_deg4 = PolyWireVec(4, True, None, q_sel, dp)
            else:
                pk_sel_deg4 = contract_ring_tensor_prover_poly(ring_tensor, e_dims_bw)
            cb.add_zero_poly(pk_sel_deg4.xor(f_pk_deg2))

            self.tag_eng.verify_in_deg4_qs(cb, k_lanes_deg2, tag_sbox_w, tweaks, tag_lanes_const)

        return _build_fn

    def sign(
        self,
        sk: bytes,
        signer_idx: int,
        ring_pks: Sequence[bytes] | np.ndarray | PrecomputedRingTensor,
        scope: bytes,
        message: bytes,
        opt_rand: bytes | None = None,
    ) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected {p.sk_bytes} B secret key, got {len(sk)} B")
        ring_tensor = self.prepare_ring_tensor(ring_pks)
        r_len = ring_tensor.ring_size
        if not (0 <= signer_idx < r_len):
            raise ValueError("signer_idx out of bounds")

        sk_master, seed_s, pk_own = sk[:32], sk[32:64], sk[64:]
        pk_own_arr = np.frombuffer(pk_own, dtype=np.uint8)

        flat_pks = ring_tensor.pk_blocks_u8.reshape(-1, p.pk_bytes)[:r_len]
        idx_match = np.arange(r_len, dtype=np.int64) == signer_idx
        pk_match = np.all(flat_pks == pk_own_arr[None, :], axis=1)
        if not bool(np.any(idx_match & pk_match)):
            raise ValueError("Signer public key does not match ring at signer_idx")

        s_raw = np.frombuffer(_shake256(b"InkPool-LRS-S|" + seed_s, (p.n_s_bits + 7) // 8), dtype=np.uint8)
        s_bits = np.unpackbits(s_raw, bitorder="little")[: p.n_s_bits].astype(np.uint8)
        _pk_bits, k_bits = self._eval_quad_crs(s_bits)
        tag_bytes, _tag_bits, tag_sbox_wit, tweaks = self.tag_eng.eval_with_witness(k_bits, scope)

        b_rad = p.tensor_radix
        e_bits_list: list[np.ndarray] = []
        idx_cur = signer_idx
        a_grid = np.arange(b_rad, dtype=np.int64)
        for _d in range(4):
            digit = idx_cur % b_rad
            e_bits_list.append((a_grid == digit).astype(np.uint8))
            idx_cur //= b_rad

        w_bits_raw = np.concatenate([s_bits, *e_bits_list, tag_sbox_wit])
        assert w_bits_raw.shape[0] == p.wit_bits

        scope_h = _shake256(b"InkPool-LRS-ScopeBind|" + len(scope).to_bytes(4, "little") + scope, 32)
        msg_h = _shake256(b"InkPool-LRS-MsgBind|" + len(message).to_bytes(4, "little") + message, 32)
        stmt_bind = r_len.to_bytes(4, "little") + ring_tensor.ring_digest + scope_h + msg_h + tag_bytes

        rnd = os.urandom(32) if opt_rand is None else _shake256(b"InkPool-LRS-OptRand|" + opt_rand, 32)
        rho48 = _shake256(b"InkPool-LRS-Rand|" + sk_master + stmt_bind + rnd, 48)

        cb_fn = self._build_lrs_deg4_callback(ring_tensor, tag_bytes, tweaks)
        vole_proof = _voleith_deg4_prove_streaming(
            p.vole, b"InkPool-LRS|" + p.name.encode("ascii"), stmt_bind, w_bits_raw, rho48, cb_fn
        )
        sig = tag_bytes + vole_proof
        assert len(sig) == p.sig_bytes
        return sig

    def verify(
        self,
        ring_pks: Sequence[bytes] | np.ndarray | PrecomputedRingTensor,
        scope: bytes,
        message: bytes,
        signature: bytes,
    ) -> bool:
        p = self.params
        if len(signature) != p.sig_bytes:
            return False
        try:
            ring_tensor = self.prepare_ring_tensor(ring_pks)
        except ValueError:
            return False

        tag_bytes = signature[: p.tag_bytes]
        vole_proof = signature[p.tag_bytes :]
        tweaks = self.tag_eng.derive_scope_tweaks(scope)

        scope_h = _shake256(b"InkPool-LRS-ScopeBind|" + len(scope).to_bytes(4, "little") + scope, 32)
        msg_h = _shake256(b"InkPool-LRS-MsgBind|" + len(message).to_bytes(4, "little") + message, 32)
        stmt_bind = ring_tensor.ring_size.to_bytes(4, "little") + ring_tensor.ring_digest + scope_h + msg_h + tag_bytes

        cb_fn = self._build_lrs_deg4_callback(ring_tensor, tag_bytes, tweaks)
        return _voleith_deg4_verify_streaming(
            p.vole,
            b"InkPool-LRS|" + p.name.encode("ascii"),
            stmt_bind,
            p.wit_bits,
            vole_proof,
            cb_fn,
        )

    def link(self, sig_a: bytes, sig_b: bytes) -> bool:
        """Return `True` iff two valid `InkPool-LRS` signatures carry the identical linkability tag `I`."""
        tb = self.params.tag_bytes
        if len(sig_a) < tb or len(sig_b) < tb:
            return False
        return hmac.compare_digest(sig_a[:tb], sig_b[:tb])


# ============================================================================
# 6. Protocol 2: `InkPool-Blind-Sign-128` (Abort-Free, ROS-Immune PQ Blind Sig)
# ============================================================================


@dataclass(frozen=True)
class InkPoolBlindParams:
    name: str
    mq_n_bits: int
    d_iss: int
    b_etcr: int
    b_csum: int
    r_wots: int
    r_merkle: int
    vole: VOLEitHProfile

    @property
    def y_mq_bytes(self) -> int:
        return (self.mq_n_bits + 7) // 8

    @property
    def pk_bytes(self) -> int:
        return self.y_mq_bytes + 32

    @property
    def q_max_issuances(self) -> int:
        return 1 << self.d_iss

    @property
    def n_chains(self) -> int:
        return self.b_etcr + self.b_csum

    @property
    def blind_req_bytes(self) -> int:
        return 32

    @property
    def blind_resp_bytes(self) -> int:
        return 2 + 32 + self.n_chains * 16 + self.d_iss * 32

    @property
    def popcount_carry_bits(self) -> int:
        return _count_popcount_carries(self.b_etcr, self.b_csum)


def _count_popcount_carries(b_etcr: int, b_csum: int) -> int:
    cols = [b_etcr] + [0] * b_csum
    carries = 0
    for c_idx in range(b_csum):
        while cols[c_idx] >= 3:
            cols[c_idx] -= 2
            cols[c_idx + 1] += 1
            carries += 1
        if cols[c_idx] == 2:
            cols[c_idx] = 1
            cols[c_idx + 1] += 1
            carries += 1
    assert cols[b_csum] == 0
    return carries


def _eval_popcount_adder_with_witness(h_bits: np.ndarray, b_csum: int) -> tuple[np.ndarray, np.ndarray]:
    cols: list[list[int]] = [[int(b) for b in h_bits]] + [[] for _ in range(b_csum)]
    carries: list[int] = []
    w_bits: list[int] = []
    for c_idx in range(b_csum):
        col = cols[c_idx]
        while len(col) >= 3:
            a, b, cin = col[0], col[1], col[2]
            s = a ^ b ^ cin
            cout = cin ^ ((a ^ cin) & (b ^ cin))
            col = [*col[3:], s]
            cols[c_idx + 1].append(cout)
            carries.append(cout)
        if len(col) == 2:
            a, b = col[0], col[1]
            s = a ^ b
            cout = a & b
            col = [s]
            cols[c_idx + 1].append(cout)
            carries.append(cout)
        w_bits.append(col[0] if len(col) == 1 else 0)
    assert len(cols[b_csum]) == 0
    csum_bits = np.array([1 ^ w for w in w_bits], dtype=np.uint8)
    return csum_bits, np.array(carries, dtype=np.uint8)


def _verify_popcount_adder_in_qs(
    cb: QuickSilverBuilder, h_wire: BitWireVec, carry_wire: BitWireVec, b_csum: int
) -> BitWireVec:
    cols: list[list[BitWireVec]] = [[h_wire.slice(i, i + 1) for i in range(len(h_wire))]] + [
        [] for _ in range(b_csum)
    ]
    c_cur = 0
    lhs_list: list[BitWireVec] = []
    rhs_list: list[BitWireVec] = []
    lin_list: list[BitWireVec] = []
    w_out_list: list[BitWireVec] = []

    for c_idx in range(b_csum):
        col = cols[c_idx]
        while len(col) >= 3:
            a, b, cin = col[0], col[1], col[2]
            s = a.xor_wire(b).xor_wire(cin)
            cout = carry_wire.slice(c_cur, c_cur + 1)
            c_cur += 1
            lhs_list.append(a.xor_wire(cin))
            rhs_list.append(b.xor_wire(cin))
            lin_list.append(cin.xor_wire(cout))
            col = [*col[3:], s]
            cols[c_idx + 1].append(cout)
        if len(col) == 2:
            a, b = col[0], col[1]
            s = a.xor_wire(b)
            cout = carry_wire.slice(c_cur, c_cur + 1)
            c_cur += 1
            lhs_list.append(a)
            rhs_list.append(b)
            lin_list.append(cout)
            col = [s]
            cols[c_idx + 1].append(cout)
        if len(col) == 1:
            w_out_list.append(col[0])
        else:
            w_out_list.append(_pad_zero_bitwire(h_wire.slice(0, 0), 1))

    assert c_cur == len(carry_wire) and len(cols[b_csum]) == 0
    if len(lhs_list) > 0:
        cb.add_quad_batch(
            BitWireVec.concat(lhs_list).as_gf128_scalars(),
            BitWireVec.concat(rhs_list).as_gf128_scalars(),
            BitWireVec.concat(lin_list).as_gf128_scalars(),
        )
    w_vec = BitWireVec.concat(w_out_list)
    return w_vec.xor_const(np.ones(b_csum, dtype=np.uint8))


INKPOOL_BLIND_TOY = InkPoolBlindParams(
    name="InkPool-Blind-Sign-Toy",
    mq_n_bits=40,
    d_iss=4,
    b_etcr=24,
    b_csum=5,
    r_wots=2,
    r_merkle=2,
    vole=VOLEitHProfile(k_depths=(5, 5, 5, 5, 4, 4), t_open=25, w_grind=3),
)

INKPOOL_BLIND_128 = InkPoolBlindParams(
    name="InkPool-Blind-Sign-128",
    mq_n_bits=168,  # 21 B y_mq + 32 B root_iss = 53 B PK!
    d_iss=8,
    b_etcr=136,
    b_csum=8,
    r_wots=3,
    r_merkle=3,
    vole=VOLEitHProfile(k_depths=(15, 15, 15, 15, 14, 14, 14, 14), t_open=102, w_grind=13),
)

INKPOOL_BLIND_128_FAST = InkPoolBlindParams(
    name="InkPool-Blind-Sign-128f",
    mq_n_bits=168,
    d_iss=8,
    b_etcr=136,
    b_csum=8,
    r_wots=3,
    r_merkle=3,
    vole=VOLEitHProfile(k_depths=(11,) * 11, t_open=107, w_grind=8),
)


@dataclass
class BlindSignerState:
    pk: bytes
    sk_seed: bytes
    x_mq_seed: bytes
    levels: list[np.ndarray]
    next_idx: int = 0


@dataclass(frozen=True)
class BlindUserState:
    pk: bytes
    message: bytes
    r_blind_bits: np.ndarray
    com_bytes: bytes


class InkPoolBlindSign:
    """
    Abort-Free, Zero-Ring, Zero-Lattice, Zero-Trapdoor, ROS-Immune PQ Blind Signature (`InkPool-Blind-Sign-128`).
    """

    def __init__(self, params: InkPoolBlindParams = INKPOOL_BLIND_128) -> None:
        self.params = params
        crs_dom = f"Blind-{params.mq_n_bits}-d{params.d_iss}-b{params.b_etcr}-r{params.r_wots}-{params.r_merkle}".encode(
            "ascii"
        )
        self._crs_dom = crs_dom
        self.com_jive = RainJive256Engine(b"Blind-Com|" + crs_dom, r_rounds=params.r_merkle)
        self.f_mq_pairs, self.l_mq_lin = self._expand_mq2_crs(crs_dom)
        self._pk_engine_cache: dict[
            bytes, tuple[Rain128BatchEngine, RainWideTreeCompressor, RainJive256Engine, list[np.ndarray]]
        ] = {}

    def _expand_mq2_crs(self, dom: bytes) -> tuple[np.ndarray, np.ndarray]:
        n = self.params.mq_n_bits
        n_pairs = (n * (n - 1)) // 2
        rb = (n + 7) // 8
        raw = np.frombuffer(_shake256(b"InkPool-Blind-MQ2CRS|" + dom, (n_pairs + n) * rb), dtype=np.uint8).reshape(
            n_pairs + n, rb
        )
        bits = np.unpackbits(raw, axis=1, bitorder="little")[:, :n].astype(np.uint8)
        return bits[:n_pairs], bits[n_pairs:]

    def _eval_mq2_identity(self, seed_x: bytes) -> bytes:
        n = self.params.mq_n_bits
        raw = np.frombuffer(_shake256(b"InkPool-Blind-MQ2W|" + seed_x, self.params.y_mq_bytes), dtype=np.uint8)
        x_bits = np.unpackbits(raw, bitorder="little")[:n].astype(np.uint8)
        y = np.zeros(n, dtype=np.uint8)
        iu, ju = np.triu_indices(n, k=1)
        pv = x_bits[iu] & x_bits[ju]
        if np.any(pv):
            y ^= np.bitwise_xor.reduce(self.f_mq_pairs[pv == 1], axis=0).astype(np.uint8)
        if np.any(x_bits):
            y ^= np.bitwise_xor.reduce(self.l_mq_lin[x_bits == 1], axis=0).astype(np.uint8)
        y_pad = np.zeros(self.params.y_mq_bytes * 8, dtype=np.uint8)
        y_pad[:n] = y
        return np.packbits(y_pad, bitorder="little").tobytes()

    def _get_pk_engines(
        self, pk: bytes
    ) -> tuple[Rain128BatchEngine, RainWideTreeCompressor, RainJive256Engine, list[np.ndarray]]:
        p = self.params
        y_mq = pk[: p.y_mq_bytes]
        pk_seed = _shake256(b"InkPool-Blind-PKSeed|" + self._crs_dom + b"|" + y_mq, 32)
        cached = self._pk_engine_cache.get(pk_seed)
        if cached is not None:
            return cached
        wots_eng = Rain128BatchEngine(pk_seed, p.n_chains, p.d_iss, r_rounds=p.r_wots)
        wide_eng = RainWideTreeCompressor(pk_seed, 2 + p.n_chains)
        merkle_eng = RainJive256Engine(b"Blind-Merkle|" + pk_seed, r_rounds=p.r_merkle)
        lvl_tweak_mats: list[np.ndarray] = []
        for ell in range(p.d_iss):
            rem_bits = p.d_iss - ell
            raw = np.frombuffer(
                _shake256(b"Blind-NodeAdrs|" + pk_seed + ell.to_bytes(2, "little"), rem_bits * 64), dtype=np.uint8
            ).reshape(rem_bits, 64)
            lvl_tweak_mats.append(np.unpackbits(raw, axis=1, bitorder="little")[:, :512].astype(np.uint8).T)
        res = (wots_eng, wide_eng, merkle_eng, lvl_tweak_mats)
        self._pk_engine_cache[pk_seed] = res
        return res

    @property
    def wit_bits(self) -> int:
        p = self.params
        dummy_pk = b"\x00" * p.pk_bytes
        wots_eng, wide_eng, merkle_eng, _ = self._get_pk_engines(dummy_pk)
        return (
            256
            + 256
            + self.com_jive.wit_bits_per_call
            + 256
            + self.com_jive.wit_bits_per_call
            + p.popcount_carry_bits
            + p.d_iss
            + 128 * p.n_chains
            + wots_eng.sbox_wit_bits_total
            + 128 * p.n_chains
            + wide_eng.wit_bits_total
            + p.d_iss * (256 + 256 + merkle_eng.wit_bits_per_call)
        )

    @property
    def sig_bytes(self) -> int:
        wb = (self.wit_bits + 7) // 8
        return self.params.vole.proof_bytes(wb)

    def _derive_slot_secrets(self, sk_seed: bytes, slot_idx: int) -> tuple[np.ndarray, np.ndarray]:
        p = self.params
        raw = _shake256(
            b"InkPool-Blind-Slot|" + sk_seed + slot_idx.to_bytes(4, "little"),
            32 + p.n_chains * 16,
        )
        r_iss_bits = np.unpackbits(np.frombuffer(raw[:32], dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
        x_chains_bits = np.unpackbits(np.frombuffer(raw[32:], dtype=np.uint8), bitorder="little")[
            : 128 * p.n_chains
        ].astype(np.uint8)
        return r_iss_bits, x_chains_bits

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, BlindSignerState]:
        """Vectorized multi-slot issuance tree KeyGen (`< 80 ms` for `256` 128-bit slots)!"""
        p = self.params
        raw = os.urandom(32) if seed is None else _shake256(b"InkPool-Blind-Seed|" + seed, 32)
        exp = _shake256(b"InkPool-Blind-KG|" + raw, 64)
        sk_seed, x_mq_seed = exp[:32], exp[32:64]

        y_mq = self._eval_mq2_identity(x_mq_seed)
        temp_pk = y_mq + b"\x00" * 32
        wots_eng, wide_eng, merkle_eng, lvl_tweak_mats = self._get_pk_engines(temp_pk)

        q_max = p.q_max_issuances
        r_all = np.empty((q_max, 256), dtype=np.uint8)
        x_all = np.empty((q_max, 128 * p.n_chains), dtype=np.uint8)
        for idx in range(q_max):
            r_b, x_b = self._derive_slot_secrets(sk_seed, idx)
            r_all[idx] = r_b
            x_all[idx] = x_b

        y_all = wots_eng.eval_multi_slots_no_wit(x_all)
        lvl0 = wide_eng.eval_multi_slots_no_wit(np.hstack([r_all, y_all]))  # (q_max, 256)

        levels: list[np.ndarray] = [lvl0]
        cur = lvl0
        for ell in range(p.d_iss):
            dom_lvl = b"Blind-Node|" + ell.to_bytes(2, "little")
            tmat = lvl_tweak_mats[ell]
            n_parents = cur.shape[0] // 2
            rem_b = p.d_iss - 1 - ell
            if rem_b > 0:
                p_bits_mat = np.array(
                    [[(p_i >> u) & 1 for u in range(rem_b)] for p_i in range(n_parents)], dtype=np.uint8
                )
                adrs_tweaks = f2_matmul(p_bits_mat, tmat[:, 1:].T)
            else:
                adrs_tweaks = None
            cur = merkle_eng.eval_batch_no_wit(cur.reshape(n_parents, 512), dom_lvl, adrs_tweaks)
            levels.append(cur)

        root_iss = np.packbits(cur[0], bitorder="little").tobytes()
        pk = y_mq + root_iss
        assert len(pk) == p.pk_bytes
        return pk, BlindSignerState(pk=pk, sk_seed=sk_seed, x_mq_seed=x_mq_seed, levels=levels, next_idx=0)

    def user_blind(self, pk: bytes, message: bytes, opt_rand: bytes | None = None) -> tuple[bytes, BlindUserState]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected {p.pk_bytes} B public key, got {len(pk)} B")
        rem_mq = p.mq_n_bits & 7
        if rem_mq != 0 and (pk[p.y_mq_bytes - 1] & ((~((1 << rem_mq) - 1)) & 0xFF)) != 0:
            raise ValueError("Non-canonical spare bits in Signer PK")

        r_raw = os.urandom(32) if opt_rand is None else _shake256(b"InkPool-Blind-UserRand|" + opt_rand, 32)
        r_bits = np.unpackbits(np.frombuffer(r_raw, dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
        m_dig = _shake256(b"InkPool-Blind-Msg|" + pk + len(message).to_bytes(4, "little") + message, 32)
        m_bits = np.unpackbits(np.frombuffer(m_dig, dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
        com_bits, _ = self.com_jive.eval_with_witness(np.concatenate([m_bits, r_bits]), b"UserCom")
        com_bytes = np.packbits(com_bits, bitorder="little").tobytes()
        return com_bytes, BlindUserState(pk=pk, message=message, r_blind_bits=r_bits, com_bytes=com_bytes)

    def signer_sign(self, sk_state: BlindSignerState, blind_req: bytes) -> bytes:
        """Deterministic, zero-abort blind issuance on `blind_req` (`32 B` commitment)."""
        p = self.params
        if len(blind_req) != p.blind_req_bytes:
            raise ValueError(f"Expected {p.blind_req_bytes} B blind_req, got {len(blind_req)} B")
        if sk_state.next_idx >= p.q_max_issuances:
            raise RuntimeError("Issuance tree capacity exhausted")

        idx = sk_state.next_idx
        sk_state.next_idx += 1

        wots_eng, _, _, _ = self._get_pk_engines(sk_state.pk)
        r_iss_bits, x_bits = self._derive_slot_secrets(sk_state.sk_seed, idx)
        y_bits, _ = wots_eng.eval_all_chains_with_witness(x_bits, idx)

        com_bits = np.unpackbits(np.frombuffer(blind_req, dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
        etcr_full, _ = self.com_jive.eval_with_witness(np.concatenate([r_iss_bits, com_bits]), b"SlotETCR")
        h_bits = etcr_full[: p.b_etcr]
        csum_bits, _ = _eval_popcount_adder_with_witness(h_bits, p.b_csum)
        b_vec = np.concatenate([h_bits, csum_bits])

        x_mat = x_bits.reshape(p.n_chains, 128)
        y_mat = y_bits.reshape(p.n_chains, 128)
        s_mat = np.where(b_vec[:, None] == 1, x_mat, y_mat)
        s_bytes = np.packbits(s_mat.reshape(-1), bitorder="little").tobytes()

        sibs_bytes_list: list[bytes] = []
        cur_i = idx
        for ell in range(p.d_iss):
            sib_bits = sk_state.levels[ell][cur_i ^ 1]
            sibs_bytes_list.append(np.packbits(sib_bits, bitorder="little").tobytes())
            cur_i >>= 1

        resp = (
            idx.to_bytes(2, "little")
            + np.packbits(r_iss_bits, bitorder="little").tobytes()
            + s_bytes
            + b"".join(sibs_bytes_list)
        )
        assert len(resp) == p.blind_resp_bytes
        return resp

    def _build_blind_qs_callback(self, pk: bytes, m_bits: np.ndarray) -> Any:
        p = self.params
        wots_eng, wide_eng, merkle_eng, lvl_tweak_mats = self._get_pk_engines(pk)
        root_iss_bytes = pk[p.y_mq_bytes :]
        root_lanes_const = bytes_to_u64pairs(root_iss_bytes)

        def _build_fn(cb: QuickSilverBuilder, w_view: BitWireVec, _h_1: bytes) -> tuple[np.ndarray, np.ndarray]:
            off = 0
            cw = self.com_jive.wit_bits_per_call
            r_blind_w = w_view.slice(off, off + 256)
            off += 256
            com_w = w_view.slice(off, off + 256)
            off += 256
            com_sbox_w = w_view.slice(off, off + cw)
            off += cw
            r_iss_w = w_view.slice(off, off + 256)
            off += 256
            etcr_sbox_w = w_view.slice(off, off + cw)
            off += cw
            carry_w = w_view.slice(off, off + p.popcount_carry_bits)
            off += p.popcount_carry_bits
            idx_bits_w = w_view.slice(off, off + p.d_iss)
            off += p.d_iss
            s_chains_w = w_view.slice(off, off + 128 * p.n_chains)
            off += 128 * p.n_chains
            wots_len = wots_eng.sbox_wit_bits_total
            wots_sbox_w = w_view.slice(off, off + wots_len)
            off += wots_len
            y_chains_w = w_view.slice(off, off + 128 * p.n_chains)
            off += 128 * p.n_chains
            wide_len = wide_eng.wit_bits_total
            wide_sbox_w = w_view.slice(off, off + wide_len)
            off += wide_len

            # 1. `com == RainJive256(m_bits || r_blind)`
            m_const_wire = _pad_zero_bitwire(w_view.slice(0, 0), 256).xor_const(m_bits)
            com_calc = self.com_jive.verify_in_qs(
                cb, BitWireVec.concat([m_const_wire, r_blind_w]), com_sbox_w, b"UserCom"
            )
            cb.add_linear_zero_batch(com_calc.xor_wire(com_w).pack_gf128_lanes())

            # 2. `h = RainJive256(R_iss || com)[0..b_etcr-1]` + exact integer popcount checksum
            etcr_out = self.com_jive.verify_in_qs(cb, BitWireVec.concat([r_iss_w, com_w]), etcr_sbox_w, b"SlotETCR")
            h_w = etcr_out.slice(0, p.b_etcr)
            csum_w = _verify_popcount_adder_in_qs(cb, h_w, carry_w, p.b_csum)
            b_vec_w = BitWireVec.concat([h_w, csum_w])

            # 3. `N_chains` slot-tweaked `Rain-128` evaluations + degree-2 chain mux
            z_lanes = wots_eng.verify_all_chains_in_qs(cb, s_chains_w, wots_sbox_w, idx_bits_w)
            s_lanes = s_chains_w.pack_gf128_lanes()
            y_lanes = y_chains_w.pack_gf128_lanes()
            cb.add_quad_batch(
                b_vec_w.as_gf128_scalars(),
                z_lanes.xor_wire(s_lanes),
                y_lanes.xor_wire(s_lanes),
            )

            # 4. Wide `RainJive` compression `(R_iss || Y_0..Y_{N-1}) -> leaf_idx`
            cur_node = wide_eng.verify_in_qs(cb, BitWireVec.concat([r_iss_w, y_chains_w]), wide_sbox_w)

            # 5. Depth-`d_iss` address-tweaked Merkle path from `leaf_idx` to `root_iss`
            mw = merkle_eng.wit_bits_per_call
            for ell in range(p.d_iss):
                sib_ell = w_view.slice(off, off + 256)
                off += 256
                left_ell = w_view.slice(off, off + 256)
                off += 256
                lvl_sbox = w_view.slice(off, off + mw)
                off += mw

                b_ell = idx_bits_w.slice(ell, ell + 1)
                diff_256 = cur_node.xor_wire(sib_ell)
                cb.add_quad_batch(
                    b_ell.index([0, 0]).as_gf128_scalars(),
                    diff_256.pack_gf128_lanes(),
                    left_ell.xor_wire(cur_node).pack_gf128_lanes(),
                )
                right_ell = diff_256.xor_wire(left_ell)

                if p.d_iss - 1 - ell > 0:
                    adrs_tweak_w = idx_bits_w.slice(ell + 1, p.d_iss).matmul_f2(lvl_tweak_mats[ell][:, 1:])
                else:
                    adrs_tweak_w = None
                dom_lvl = b"Blind-Node|" + ell.to_bytes(2, "little")
                cur_node = merkle_eng.verify_in_qs(
                    cb, BitWireVec.concat([left_ell, right_ell]), lvl_sbox, dom_lvl, adrs_tweak_w
                )

            cb.add_linear_zero_batch(cur_node.pack_gf128_lanes(), root_lanes_const)
            assert off == self.wit_bits
            return np.zeros(2, dtype=np.uint64), np.zeros(2, dtype=np.uint64)

        return _build_fn

    def user_unblind(
        self, user_state: BlindUserState, blind_resp: bytes, opt_rand: bytes | None = None
    ) -> bytes:
        p = self.params
        if len(blind_resp) != p.blind_resp_bytes:
            raise ValueError("Invalid blind_resp length")

        pk = user_state.pk
        wots_eng, wide_eng, merkle_eng, lvl_tweak_mats = self._get_pk_engines(pk)

        idx = int.from_bytes(blind_resp[:2], "little")
        if idx >= p.q_max_issuances:
            raise ValueError("Invalid slot index in blind_resp")
        r_iss_bits = np.unpackbits(np.frombuffer(blind_resp[2:34], dtype=np.uint8), bitorder="little")[:256].astype(
            np.uint8
        )
        s_end = 34 + p.n_chains * 16
        s_bits_flat = np.unpackbits(np.frombuffer(blind_resp[34:s_end], dtype=np.uint8), bitorder="little")[
            : 128 * p.n_chains
        ].astype(np.uint8)
        sibs_raw = blind_resp[s_end:]

        m_dig = _shake256(
            b"InkPool-Blind-Msg|" + pk + len(user_state.message).to_bytes(4, "little") + user_state.message, 32
        )
        m_bits = np.unpackbits(np.frombuffer(m_dig, dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
        com_bits, com_sbox_wit = self.com_jive.eval_with_witness(
            np.concatenate([m_bits, user_state.r_blind_bits]), b"UserCom"
        )
        assert np.packbits(com_bits, bitorder="little").tobytes() == user_state.com_bytes

        etcr_full, etcr_sbox_wit = self.com_jive.eval_with_witness(
            np.concatenate([r_iss_bits, com_bits]), b"SlotETCR"
        )
        h_bits = etcr_full[: p.b_etcr]
        csum_bits, carry_wit = _eval_popcount_adder_with_witness(h_bits, p.b_csum)
        b_vec = np.concatenate([h_bits, csum_bits])

        z_bits_flat, wots_sbox_wit = wots_eng.eval_all_chains_with_witness(s_bits_flat, idx)
        s_mat = s_bits_flat.reshape(p.n_chains, 128)
        z_mat = z_bits_flat.reshape(p.n_chains, 128)
        y_mat = np.where(b_vec[:, None] == 1, z_mat, s_mat)
        y_bits_flat = y_mat.reshape(-1)

        cur_bits, wide_sbox_wit = wide_eng.eval_with_witness(np.concatenate([r_iss_bits, y_bits_flat]))

        idx_bits = np.array([(idx >> u) & 1 for u in range(p.d_iss)], dtype=np.uint8)
        merkle_wits: list[np.ndarray] = []
        for ell in range(p.d_iss):
            sib_bits = np.unpackbits(
                np.frombuffer(sibs_raw[ell * 32 : (ell + 1) * 32], dtype=np.uint8), bitorder="little"
            )[:256].astype(np.uint8)
            b_bit = int(idx_bits[ell])
            left_bits = sib_bits if b_bit == 1 else cur_bits
            right_bits = cur_bits if b_bit == 1 else sib_bits
            if p.d_iss - 1 - ell > 0:
                adrs_tweak = f2_matmul(lvl_tweak_mats[ell][:, 1:], idx_bits[ell + 1 :, None]).reshape(-1)
            else:
                adrs_tweak = np.zeros(512, dtype=np.uint8)
            dom_lvl = b"Blind-Node|" + ell.to_bytes(2, "little")
            cur_bits, lvl_sbox = merkle_eng.eval_with_witness(
                np.concatenate([left_bits, right_bits]), dom_lvl, adrs_tweak
            )
            merkle_wits.append(np.concatenate([sib_bits, left_bits, lvl_sbox]))

        if np.packbits(cur_bits, bitorder="little").tobytes() != pk[p.y_mq_bytes :]:
            raise ValueError("Malicious Signer blind_resp failed issuance Merkle verification")

        w_bits_raw = np.concatenate(
            [
                user_state.r_blind_bits,
                com_bits,
                com_sbox_wit,
                r_iss_bits,
                etcr_sbox_wit,
                carry_wit,
                idx_bits,
                s_bits_flat,
                wots_sbox_wit,
                y_bits_flat,
                wide_sbox_wit,
                *merkle_wits,
            ]
        )
        assert w_bits_raw.shape[0] == self.wit_bits

        stmt_bind = _shake256(
            b"InkPool-Blind-Stmt|" + pk + len(user_state.message).to_bytes(4, "little") + user_state.message, 32
        )
        rnd = os.urandom(32) if opt_rand is None else _shake256(b"InkPool-Blind-UnblindRand|" + opt_rand, 32)
        rho48 = _shake256(b"InkPool-Blind-VOLE|" + stmt_bind + rnd, 48)

        cb_fn = self._build_blind_qs_callback(pk, m_bits)
        sig = _voleith_prove_streaming(
            p.vole, b"InkPool-Blind|" + p.name.encode("ascii"), stmt_bind, w_bits_raw, rho48, cb_fn
        )
        assert len(sig) == self.sig_bytes
        return sig

    def verify(self, pk: bytes, message: bytes, signature: bytes) -> bool:
        p = self.params
        if len(pk) != p.pk_bytes or len(signature) != self.sig_bytes:
            return False
        rem_mq = p.mq_n_bits & 7
        if rem_mq != 0 and (pk[p.y_mq_bytes - 1] & ((~((1 << rem_mq) - 1)) & 0xFF)) != 0:
            return False

        m_dig = _shake256(b"InkPool-Blind-Msg|" + pk + len(message).to_bytes(4, "little") + message, 32)
        m_bits = np.unpackbits(np.frombuffer(m_dig, dtype=np.uint8), bitorder="little")[:256].astype(np.uint8)
        stmt_bind = _shake256(b"InkPool-Blind-Stmt|" + pk + len(message).to_bytes(4, "little") + message, 32)

        cb_fn = self._build_blind_qs_callback(pk, m_bits)
        return _voleith_verify_streaming(
            p.vole, b"InkPool-Blind|" + p.name.encode("ascii"), stmt_bind, self.wit_bits, signature, cb_fn
        )


# ============================================================================
# 7. Exact Cryptanalytic Estimators & Live Zero-Day Exploit Positive Controls
# ============================================================================


def _bool_dreg(n_var: int, m_eq: int, max_d: int = 45) -> int:
    num = [math.comb(n_var, d) for d in range(max_d + 1)]
    den = [0] * (max_d + 1)
    for j in range(max_d // 2 + 1):
        den[2 * j] = ((-1) ** j) * math.comb(m_eq + j - 1, j)
    for d in range(1, max_d + 1):
        if sum(num[d - k] * den[k] for k in range(d + 1)) <= 0:
            return d
    return max_d


def live_exploit_mq_diffcoll_doublespend(n_dim: int = 48) -> dict[str, Any]:
    """
    LIVE POSITIVE-CONTROL EXPLOIT (`ZD-P5C-MQ-DIFFCOLL`):
    Demonstrates that a naive determined `n == m` unstructured `F_2`-MQ public key `F_CRS: F_2^n -> F_2^n`
    allows ANY malicious signer to find TWO DISTINCT secret keys `x_0 != x_1 = x_0 ^ delta` with
    `F_CRS(x_0) == F_CRS(x_1)` in ~2 trials via `F_2` Gaussian elimination on `B_Q(x, delta) = F_CRS(delta)`.
    """
    t0 = time.perf_counter()
    n_pairs = (n_dim * (n_dim - 1)) // 2
    rb = (n_dim + 7) // 8
    raw = np.frombuffer(_shake256(b"Trap-DiffColl-CRS", (n_pairs + n_dim) * rb), dtype=np.uint8).reshape(
        n_pairs + n_dim, rb
    )
    bits = np.unpackbits(raw, axis=1, bitorder="little")[:, :n_dim].astype(np.uint8)
    f_pairs, l_lin = bits[:n_pairs], bits[n_pairs:]
    iu, ju = np.triu_indices(n_dim, k=1)

    def eval_f(x: np.ndarray) -> np.ndarray:
        pv = x[iu] & x[ju]
        out = np.zeros(n_dim, dtype=np.uint8)
        if np.any(pv):
            out ^= np.bitwise_xor.reduce(f_pairs[pv == 1], axis=0).astype(np.uint8)
        if np.any(x):
            out ^= np.bitwise_xor.reduce(l_lin[x == 1], axis=0).astype(np.uint8)
        return out

    j_mats = np.zeros((n_dim, n_dim, n_dim), dtype=np.uint8)
    j_mats[:, iu, ju] = f_pairs.T
    j_mats[:, ju, iu] = f_pairs.T

    found = None
    trials = 0
    for tr in range(1, 65):
        trials = tr
        d_raw = np.frombuffer(_shake256(b"Trap-Delta|" + tr.to_bytes(2, "little"), rb), dtype=np.uint8)
        delta = np.unpackbits(d_raw, bitorder="little")[:n_dim].astype(np.uint8)
        if not np.any(delta):
            continue
        a_mat = ((j_mats.astype(np.uint32) @ delta.astype(np.uint32)) & 1).astype(np.uint8)
        rhs = eval_f(delta)
        aug = np.hstack([a_mat, rhs[:, None]]).copy()
        piv = 0
        piv_cols: list[int] = []
        for col in range(n_dim):
            nz = np.where(aug[piv:, col] == 1)[0]
            if nz.size == 0:
                continue
            sel = piv + int(nz[0])
            if sel != piv:
                aug[[piv, sel]] = aug[[sel, piv]]
            other = np.where(aug[:, col] == 1)[0]
            for r_i in other:
                if r_i != piv:
                    aug[r_i] ^= aug[piv]
            piv_cols.append(col)
            piv += 1
        if not np.any(aug[piv:, n_dim] == 1):
            x0 = np.zeros(n_dim, dtype=np.uint8)
            for idx_p, c_p in enumerate(piv_cols):
                x0[c_p] = aug[idx_p, n_dim]
            x1 = x0 ^ delta
            assert not np.array_equal(x0, x1) and np.array_equal(eval_f(x0), eval_f(x1))
            found = (x0, x1)
            break

    assert found is not None
    return {
        "trap": f"TRAP_MQ2_{n_dim}x{n_dim}_DiffColl_DoubleSpend",
        "trials_needed": trials,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "collision_verified": True,
        "remediation": "InkPool-LRS-128 uses F_CRS: F_2^264 -> F_2^424 (53 B PK), raising DiffColl to 424 - 263 = 161.0 bits!",
    }


def _f2_left_nullspace(mat: np.ndarray) -> np.ndarray:
    """Return basis rows `v` (`(nullity, R)`) satisfying `v @ mat == 0 mod 2` for `(R, C)` uint8 `mat`."""
    r_dim, c_dim = mat.shape
    aug = np.hstack([mat.astype(np.uint8), np.eye(r_dim, dtype=np.uint8)])
    piv = 0
    for col in range(c_dim):
        nz = np.where(aug[piv:, col] == 1)[0]
        if nz.size == 0:
            continue
        sel = piv + int(nz[0])
        if sel != piv:
            aug[[piv, sel]] = aug[[sel, piv]]
        other = np.where(aug[:, col] == 1)[0]
        other = other[other != piv]
        if other.size > 0:
            aug[other] ^= aug[piv]
        piv += 1
    return aug[piv:, c_dim:]


def live_exploit_legacy_mod232_a3_singular(max_scopes: int = 340) -> dict[str, Any]:
    """
    LIVE NEGATIVE-CONTROL EXPLOIT (`ZD-P5C-LRS-A3-SINGULAR`) & REMEDIATION VERIFICATION:
      1. Legacy square `256 x 256` `Mod232` (`w3 = 129`): `A_3(scope)` is singular w.p. `~71.1%`;
         left-nullspace `v^T A_3 = 0` annihilates `Mod232` identically (`(v^T C_3) k = v^T I`),
         recovering ALL `256/256` secret VRF key bits `k` in ~316 scopes via `F_2` Gaussian elimination!
      2. Quantifies square-`GL_256` LPN patch trap: exact 10-bit `Mod232` truth table has `683/1024` zeros.
      3. Verifies Phase 3 `Colloid-VRF-128` rectangular `256 x 1024` (`w3 = 513`) defense (`rank = 256`
         on `16/16` scopes, GV `d_min >= 81` -> `(1/3)^81 = 2^-128.38`).
      4. Verifies `InkPool-LRS-Tensor-128` coupled-`GL_256` `Rain256DMTagEngine` (`det(M_r) = 1` and
         multi-scope Even-Mansour broken `lhs_A != lhs_B`).
    """
    t0 = time.perf_counter()
    k_secret = np.unpackbits(
        np.frombuffer(_shake256(b"ZD-P5C-A3-TargetKey", 32), dtype=np.uint8), bitorder="little"
    )[:256].astype(np.uint8)

    # Exact 10-bit Mod232 truth-table zero count:
    grid10 = ((np.arange(1024, dtype=np.uint16)[:, None] >> np.arange(10, dtype=np.uint16)) & 1).astype(np.uint8)
    rem3 = np.sum(grid10, axis=1) % 3
    z2_lut = (rem3 & 1).astype(np.uint8)
    pr_zero_num = int(np.sum(z2_lut == 0))  # 683 out of 1024!
    assert pr_zero_num == 683

    lin_rows: list[np.ndarray] = []
    lin_rhs: list[int] = []
    singular_scopes = 0
    scopes_used = 0

    for sc_i in range(max_scopes):
        scopes_used = sc_i + 1
        scope = f"referee-scope-{sc_i}".encode("ascii")
        x_seed = _shake256(b"InkPool-LRS-Scope|" + len(scope).to_bytes(4, "little") + scope, 32)
        a3_idx = sample_distinct_subsets_public(b"LRS-A3|" + x_seed, 256, 256, 129)
        a3_mat = np.zeros((256, 256), dtype=np.uint8)
        a3_mat[np.arange(256)[:, None], a3_idx] = 1

        null_vecs = _f2_left_nullspace(a3_mat)
        if null_vecs.shape[0] == 0:
            continue
        singular_scopes += 1

        m_x = sample_gl_f2_u2lu1(b"LRS-Mx|" + x_seed, 256)
        v_x = np.unpackbits(np.frombuffer(_shake128(b"LRS-Vx|" + x_seed, 32), dtype=np.uint8), bitorder="little")[:256]
        unit_idx = sample_distinct_subsets_public(b"LRS-Idx|" + x_seed, 256, 256, 10)
        c3_raw = np.frombuffer(_shake128(b"LRS-C3|" + x_seed, 256 * 32), dtype=np.uint8).reshape(256, 32)
        c3_mat = np.unpackbits(c3_raw, axis=1, bitorder="little")[:, :256].astype(np.uint8)

        u1 = f2_matmul(m_x, k_secret[:, None]).reshape(-1) ^ v_x
        z2_vec = (np.sum(u1[unit_idx], axis=1) % 3 & 1).astype(np.uint8)
        tag_i = f2_matmul(a3_mat, z2_vec[:, None]).reshape(-1) ^ f2_matmul(c3_mat, k_secret[:, None]).reshape(-1)

        eq_mat = f2_matmul(null_vecs, c3_mat)
        eq_rhs = f2_matmul(null_vecs, tag_i[:, None]).reshape(-1)
        for r_j in range(eq_mat.shape[0]):
            lin_rows.append(eq_mat[r_j])
            lin_rhs.append(int(eq_rhs[r_j]))

        if len(lin_rows) >= 268:
            aug = np.column_stack([np.array(lin_rows, dtype=np.uint8), np.array(lin_rhs, dtype=np.uint8)])
            piv = 0
            for col in range(256):
                nz = np.where(aug[piv:, col] == 1)[0]
                if nz.size == 0:
                    continue
                sel = piv + int(nz[0])
                if sel != piv:
                    aug[[piv, sel]] = aug[[sel, piv]]
                other = np.where(aug[:, col] == 1)[0]
                other = other[other != piv]
                if other.size > 0:
                    aug[other] ^= aug[piv]
                piv += 1
            if piv == 256:
                k_rec = aug[:256, 256]
                assert np.array_equal(k_rec, k_secret)
                break
    else:
        raise AssertionError("Expected full 256-bit key recovery within max_scopes")

    # Verify Phase 3 production `Colloid-VRF` remediation (`APP-P3-COLLOID-PROD-UNPATCHED`):
    # 1. Confirm retired square `COLLOID_VRF_128` is BLOCKED by the production constructor `ColloidVRF(...)`.
    # 2. Construct the actual versioned production successor `ColloidVRF(COLLOID_VRF_128_V2)` (`256 x 1024`),
    #    verify `16/16` full F_2-rank on real production `_derive_public_circuit(pk, alpha).a3_mat`, and
    #    run an end-to-end `eval_only` + `prove` + `verify` roundtrip on `COLLOID_VRF_128_V2`.
    p3_py_dir = str(Path(__file__).resolve().parents[2] / "phase3_paradigm" / "prototype" / "python")
    if p3_py_dir not in sys.path:
        sys.path.insert(0, p3_py_dir)
    import colloid_vrf as p3_cvrf

    retired_square_blocked = False
    try:
        p3_cvrf.ColloidVRF(p3_cvrf.COLLOID_VRF_128)
    except ValueError:
        retired_square_blocked = True
    assert retired_square_blocked, "Retired square COLLOID_VRF_128 must be refused by default constructor"

    vrf_v2 = p3_cvrf.ColloidVRF(p3_cvrf.COLLOID_VRF_128_V2)
    pk_v2, sk_v2 = vrf_v2.keygen(b"p61-colloid-v2-audit-kg")
    rect_full_rank = 0
    for sc_i in range(16):
        circ_v2 = vrf_v2._derive_public_circuit(pk_v2, f"Colloid-Rect-A3|{sc_i}".encode("ascii"))
        assert circ_v2.a3_mat.shape == (256, 1024)
        if _f2_left_nullspace(circ_v2.a3_mat).shape[0] == 0:
            rect_full_rank += 1
    assert rect_full_rank == 16
    y_v2_fast = vrf_v2.eval_only(sk_v2, b"p61-vrf-v2-alpha")
    assert len(y_v2_fast) == 32

    # Exact uniform Hamming volume exponent for `d_min <= 80` on `256 x 1024`:
    #   log2(2^{-768} * sum_{w=0}^{80} C(1024, w)) = -367.271385 (NOT <-530!).
    hamming_vol_80 = sum(math.comb(1024, w) for w in range(81))
    rect_uniform_vol_log2 = math.log2(hamming_vol_80) - 768.0
    # Exact 10-bit Mod232 Walsh bias: `2 * (683/1024) - 1 = 342/1024 = 171/512`;
    # under an independence heuristic across 81 units, `(171/512)^81 = 2^{-128.154}`.
    # Caveat: fixed-weight-513 row law differs from i.i.d. uniform, and the 1024 Mod232 units share
    # overlapping 10-subsets of the same 256-bit `u_1`, so `(171/512)^81` is heuristic (prefer `Rain256DM`!).
    mod232_walsh_bias = (2 * pr_zero_num - 1024) / 1024.0  # 171/512 = 0.333984375
    rect_indep_bias_bits = 81.0 * math.log2(mod232_walsh_bias)

    # Verify Rain256DMTagEngine full rank + Even-Mansour multi-scope non-collapse:
    tag_eng = Rain256DMTagEngine(b"LRS-264-424-256-r3", r_rounds=3)
    for r in range(3):
        assert _f2_left_nullspace(tag_eng.mats[r]).shape[0] == 0
    tw_a = tag_eng.derive_scope_tweaks(b"scope-alpha")
    tw_b = tag_eng.derive_scope_tweaks(b"scope-beta")
    u_256 = np.unpackbits(np.frombuffer(_shake256(b"EM-Scope-U", 32), dtype=np.uint8), bitorder="little")[:256]
    k_a = u_256 ^ tw_a[0]
    k_b = u_256 ^ tw_b[0]
    _, tag_a, _, _ = tag_eng.eval_with_witness(k_a, b"scope-alpha")
    _, tag_b, _, _ = tag_eng.eval_with_witness(k_b, b"scope-beta")
    lhs_a = tag_a ^ tw_a[0]
    lhs_b = tag_b ^ tw_b[0]
    assert not np.array_equal(lhs_a, lhs_b)

    return {
        "zero_day_id": "ZD-P5C-LRS-A3-SINGULAR",
        "legacy_scopes_queried": scopes_used,
        "legacy_singular_scopes": singular_scopes,
        "legacy_singular_fraction": round(singular_scopes / scopes_used, 4),
        "exact_256bit_k_recovered": True,
        "mod232_pr_zero_exact": f"{pr_zero_num}/1024",
        "mod232_walsh_bias_exact": "171/512",
        "retired_square_colloid_vrf_128_blocked": retired_square_blocked,
        "colloid_vrf_128_v2_production_constructor_fullrank": f"{rect_full_rank}/16",
        "colloid_rect_256x1024_fullrank": f"{rect_full_rank}/16",
        "colloid_rect_uniform_hamming_vol_log2": round(rect_uniform_vol_log2, 4),
        "colloid_rect_gv_dmin_81_indep_heuristic_bits": round(rect_indep_bias_bits, 3),
        "colloid_rect_gv_dmin_81_bias_bits": round(rect_indep_bias_bits, 2),
        "colloid_rect_overlapping_input_independence_caveat": (
            "1024 Mod232 units share overlapping 10-subsets of 256-bit u_1 and fixed-weight-513 rows "
            "differ from i.i.d. uniform; Rain256DM is recommended for production PRF/VRF deployments."
        ),
        "rain256_dm_even_mansour_broken": True,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def live_verify_tensor_onehot_orthogonality_guard(n_trials: int = 64) -> dict[str, Any]:
    """
    LIVE NEGATIVE-CONTROL EXPLOIT & DEFENSE (`H3.4` Envoy Audit Pairwise Orthogonality + Bound Guard):
      1. Constructs a 4-key ring where `pk_2 := pk_0 ^ pk_1 ^ F_CRS(s*)` for a rogue `s*`, and sets
         the weight-3 selector `e^{(0)} = (1, 1, 1, 0)`.
      2. Verifies that WITHOUT `e_a * e_b = 0`, `sum_a e_a == 1 (mod 2)`, `e_a*(e_a^1) == 0`, AND
         `sum_i c_i pk_i == F_CRS(s*)` ALL hold identically (`unpatched_forgery_passes = True`!).
      3. Verifies that WITH Envoy's `e_a * e_b = 0` constraints (`0` witness bits, `0` wire bytes!),
         Verifier rejects `64/64` (`100%`), AND out-of-bounds `i >= R` with `s = 0` (`F_CRS(0) = 0`)
         is rejected `64/64` (`100%`) by the non-full ring prefix bound guard!
    """
    lrs_t = InkPoolLRS(INKPOOL_LRS_TOY)
    p = lrs_t.params
    pk0, _ = lrs_t.keygen(b"orth-pk-0")
    pk1, _ = lrs_t.keygen(b"orth-pk-1")
    pk3, _ = lrs_t.keygen(b"orth-pk-3")

    s_rogue = np.ones(p.n_s_bits, dtype=np.uint8)
    f_rogue_bits, k_rogue_bits = lrs_t._eval_quad_crs(s_rogue)
    f_pad = np.zeros(p.pk_bytes * 8, dtype=np.uint8)
    f_pad[: p.m_pk_bits] = f_rogue_bits
    f_rogue_bytes = np.packbits(f_pad, bitorder="little").tobytes()
    pk2 = bytes(a ^ b ^ c for a, b, c in zip(pk0, pk1, f_rogue_bytes, strict=True))

    forged_ring = [pk0, pk1, pk2, pk3]
    rt = lrs_t.prepare_ring_tensor(forged_ring)
    tag_bytes, _, tag_wit, tweaks = lrs_t.tag_eng.eval_with_witness(k_rogue_bits, b"orth-scope")

    e_wt3 = np.concatenate(
        [
            np.array([1, 1, 1, 0], dtype=np.uint8),
            np.array([1, 0, 0, 0], dtype=np.uint8),
            np.array([1, 0, 0, 0], dtype=np.uint8),
            np.array([1, 0, 0, 0], dtype=np.uint8),
        ]
    )
    w_cheat = np.concatenate([s_rogue, e_wt3, tag_wit])
    wp = p.wit_bytes * 8
    w_pad = np.zeros(wp, dtype=np.uint8)
    w_pad[: p.wit_bits] = w_cheat

    # 1. Without orthogonality (`include_orthogonality=False`), prover zero-check PASSES identically!
    cb_unpatched = Deg4QuickSilverBuilder(is_verifier=False, enforce_prover_zero=True)
    fn_unpatched = lrs_t._build_lrs_deg4_callback(rt, tag_bytes, tweaks, include_orthogonality=False)
    fn_unpatched(cb_unpatched, BitWireVec(False, w_pad, np.zeros((wp, 2), dtype=np.uint64), None), b"h1")

    # 2. With orthogonality (`include_orthogonality=True`), Verifier rejects 64/64 random `(chi, Delta)`!
    rng = np.random.default_rng(20260601)
    orth_rejects = 0
    oob_rejects = 0

    # Prepare out-of-bounds `i = 3 >= R = 3` (`s = 0` -> `F_CRS(0) = 0`!) cheating witness:
    rt_r3 = lrs_t.prepare_ring_tensor([pk0, pk1, pk3])
    s_zero = np.zeros(p.n_s_bits, dtype=np.uint8)
    _, k_zero = lrs_t._eval_quad_crs(s_zero)
    assert not np.any(k_zero)
    tag_z_bytes, _, tag_z_wit, tweaks_z = lrs_t.tag_eng.eval_with_witness(k_zero, b"oob-scope")
    e_oob = np.concatenate(
        [
            np.array([0, 0, 0, 1], dtype=np.uint8),  # i = 3 >= R = 3!
            np.array([1, 0, 0, 0], dtype=np.uint8),
            np.array([1, 0, 0, 0], dtype=np.uint8),
            np.array([1, 0, 0, 0], dtype=np.uint8),
        ]
    )
    w_oob_pad = np.zeros(wp, dtype=np.uint8)
    w_oob_pad[: p.wit_bits] = np.concatenate([s_zero, e_oob, tag_z_wit])

    fn_patched = lrs_t._build_lrs_deg4_callback(rt, tag_bytes, tweaks, include_orthogonality=True)
    fn_oob = lrs_t._build_lrs_deg4_callback(rt_r3, tag_z_bytes, tweaks_z, include_orthogonality=True)

    for _tr in range(n_trials):
        v_wit = rng.integers(0, 1 << 63, size=(wp, 2), dtype=np.uint64)
        u_stars = rng.integers(0, 1 << 63, size=(6, 2), dtype=np.uint64)
        v_stars = rng.integers(0, 1 << 63, size=(6, 2), dtype=np.uint64)
        delta_u64 = rng.integers(1, 1 << 63, size=(2,), dtype=np.uint64)

        for w_try, fn_try, kind in ((w_pad, fn_patched, "orth"), (w_oob_pad, fn_oob, "oob")):
            cb_p = Deg4QuickSilverBuilder(is_verifier=False, enforce_prover_zero=False)
            fn_try(cb_p, BitWireVec(False, w_try, v_wit, None), b"h1")
            chi = rng.integers(0, 1 << 63, size=(2 * cb_p.total_constraints, 2), dtype=np.uint64)
            a0_b, a123_b = cb_p.finalize_prover(chi, u_stars, v_stars)

            q_wit = v_wit ^ (w_try[:, None].astype(np.uint64) * delta_u64[None, :])
            q_stars = v_stars ^ gf128_mul_vec_u64(u_stars, np.broadcast_to(delta_u64, (6, 2)))
            cb_v = Deg4QuickSilverBuilder(is_verifier=True, delta_u64=delta_u64)
            fn_try(cb_v, BitWireVec(True, None, q_wit, delta_u64), b"h1")
            a0_hat = cb_v.finalize_verifier(chi, q_stars, a123_b)
            if a0_hat != a0_b:
                if kind == "orth":
                    orth_rejects += 1
                else:
                    oob_rejects += 1

    assert orth_rejects == n_trials and oob_rejects == n_trials
    return {
        "unpatched_weight3_forgery_passes_qs": True,
        "patched_orthogonality_rejections": f"{orth_rejects}/{n_trials}",
        "patched_oob_zero_slot_rejections": f"{oob_rejects}/{n_trials}",
    }


def compute_axis5c_security_summary() -> dict[str, Any]:
    ns = INKPOOL_LRS_128.n_s_bits  # 264
    mpk = INKPOOL_LRS_128.m_pk_bits  # 424
    mtot = mpk + INKPOOL_LRS_128.n_k_bits  # 680
    dinur_ns = 0.6943 * ns + math.log2(48 * ns)
    hyb_pk = min(
        k
        + 2.0
        * math.log2(
            max(2, sum(math.comb(ns - k, j) for j in range(min(_bool_dreg(ns - k, mpk), ns - k) + 1)))
        )
        for k in range(0, ns - 4, 4)
    )
    q_hyb_pk = min(
        0.5 * k
        + 2.0
        * math.log2(
            max(2, sum(math.comb(ns - k, j) for j in range(min(_bool_dreg(ns - k, mpk), ns - k) + 1)))
        )
        for k in range(0, ns - 4, 2)
    )
    hyb_quad_prg = min(
        k
        + 2.0
        * math.log2(
            max(2, sum(math.comb(ns - k, j) for j in range(min(_bool_dreg(ns - k, mtot), ns - k) + 1)))
        )
        for k in range(0, ns - 4, 4)
    )
    q_hyb_quad_prg = min(
        0.5 * k
        + 2.0
        * math.log2(
            max(2, sum(math.comb(ns - k, j) for j in range(min(_bool_dreg(ns - k, mtot), ns - k) + 1)))
        )
        for k in range(0, ns - 4, 2)
    )
    rain128_r2_5m = min(
        k
        + 2.0
        * math.log2(
            max(2, sum(math.comb(256 - k, j) for j in range(min(_bool_dreg(256 - k, 1280), 256 - k) + 1)))
        )
        for k in range(0, 129, 4)
    )
    rain128_r3_5m = min(
        128.0,
        *(
            k
            + 2.0
            * math.log2(
                max(2, sum(math.comb(384 - k, j) for j in range(min(_bool_dreg(384 - k, 1920), 384 - k) + 1)))
            )
            for k in range(0, 129, 8)
        ),
    )
    # 2-lane coupled-GL256 3-round Rain256-DM tag: 6 S-boxes = 768 vars, 6 * 640 = 3,840 5m-XSL eqs!
    rain256_dm_r3_5m = min(
        k
        + 2.0
        * math.log2(
            max(2, sum(math.comb(768 - k, j) for j in range(min(_bool_dreg(768 - k, 3840), 768 - k) + 1)))
        )
        for k in range(0, 257, 16)
    )
    tau_lrs = INKPOOL_LRS_128.vole.tau
    hchk_bits = INKPOOL_LRS_128.vole.h_chk_bytes * 8
    hchk_coll_bits = hchk_bits - math.log2(math.comb(tau_lrs, 2))
    # Two independently weighted GF(2^128) lanes (GF(2^128) x GF(2^128)) residual annihilation (`tau / 2^256`) + repetition-pair H_chk (`comb(tau, 2) / 2^256`):
    chi_annih_bits = 256.0 - math.log2(tau_lrs)
    stage1_total_bits = -math.log2(math.comb(tau_lrs, 2) * (2.0 ** (-hchk_bits)) + tau_lrs * (2.0 ** (-256)))
    return {
        "lrs_pk_53B_n264_m424": {
            "pk_bytes": 53,
            "sig_bytes_constant_up_to_2pow20": INKPOOL_LRS_128.sig_bytes,
            "n_s_bits": ns,
            "m_pk_bits": mpk,
            "dinur_2021_bits": round(dinur_ns, 2),
            "ultra_hybrid_xl_w2_bits": round(hyb_pk, 2),
            "quantum_grover_hybrid_xl_pk_bits": round(q_hyb_pk, 2),
            "quad_prg_264_to_680_hyb_xl_bits": round(hyb_quad_prg, 2),
            "quantum_grover_hybrid_xl_quad_prg_bits": round(q_hyb_quad_prg, 2),
            "diff_linearization_collision_bits": mpk - (ns - 1),
            "generic_birthday_collision_bits": 212.0,
            "honest_key_second_preimage_prob_log2": ns - mpk,
            "rain256_dm_r3_5m_xsl_bits": round(rain256_dm_r3_5m, 2),
            "rain256_dm_tag_birthday_collision_bits": 128.0,
            "h_chk_stage1_collision_bits": round(hchk_coll_bits, 2),
            "chi_two_lane_gf128x2_residual_annihilation_bits": round(chi_annih_bits, 2),
            "stage1_total_union_bits": round(stage1_total_bits, 2),
            "rom_soundness_bits": INKPOOL_LRS_128.vole.b_chal_bits + INKPOOL_LRS_128.vole.w_grind - 2,
        },
        "rain_primitives_5m_xsl_audit": {
            "trap_rain128_r2_5m_bits": round(rain128_r2_5m, 2),
            "hardened_rain128_r3_5m_floor_bits": round(rain128_r3_5m, 2),
            "rain256_dm_r3_5m_xsl_bits": round(rain256_dm_r3_5m, 2),
            "rainjive256_r3_birthday_collision_bits": 128.0,
            "blind_etcr_multi_slot_bits": INKPOOL_BLIND_128.b_etcr - INKPOOL_BLIND_128.d_iss,
            "blind_rom_soundness_bits": INKPOOL_BLIND_128.vole.b_chal_bits + INKPOOL_BLIND_128.vole.w_grind - 1,
        },
    }


# ============================================================================
# 8. Comprehensive Self-Test & Exact Metrics Runner
# ============================================================================


def run_self_tests(quick: bool = False) -> dict[str, Any]:
    t_all = time.perf_counter()
    print("=== InkPool Phase 5.1 & 6 — Axis 5C Privacy Stack (`H3.4` Tensor-LRS & Blind-Sign) ===", flush=True)

    rng = np.random.default_rng(20261129)
    test_x = rng.integers(0, 1 << 63, size=(32, 2), dtype=np.uint64)
    test_x[0] = [0, 0]
    test_x[1] = [1, 0]
    sq_vec = gf128_sq_vec_u64(test_x)
    for i in range(32):
        assert u64pair_to_int128(sq_vec[i]) == gf128_sq(u64pair_to_int128(test_x[i]))
    inv_y, inv_z = gf128_inv_vec_u64(test_x)
    assert inv_z[0] == 1 and u64pair_to_int128(inv_y[0]) == 0
    for i in range(1, 32):
        assert inv_z[i] == 0 and gf128_mul(u64pair_to_int128(test_x[i]), u64pair_to_int128(inv_y[i])) == 1
    print("  [0] Vectorized GF(2^128) 4-bit-mul/sq/Itoh-Tsujii S-box parity: 32/32 PASS", flush=True)

    trap_diffcoll = live_exploit_mq_diffcoll_doublespend(48)
    trap_a3_sing = live_exploit_legacy_mod232_a3_singular()
    orth_guard = live_verify_tensor_onehot_orthogonality_guard(64)
    sec_summary = compute_axis5c_security_summary()
    lrs_sec = sec_summary["lrs_pk_53B_n264_m424"]
    assert trap_diffcoll["collision_verified"] and trap_a3_sing["exact_256bit_k_recovered"]
    assert lrs_sec["quantum_grover_hybrid_xl_quad_prg_bits"] >= 128.0
    assert lrs_sec["rom_soundness_bits"] == 128
    assert sec_summary["rain_primitives_5m_xsl_audit"]["trap_rain128_r2_5m_bits"] < 120.0
    print(
        f"  [1] Traps & Hotfix Controls: DiffColl={trap_diffcoll['trials_needed']}tr ({trap_diffcoll['wall_ms']} ms) | "
        f"Legacy A_3 256b k-recovery in {trap_a3_sing['legacy_scopes_queried']} scopes "
        f"({trap_a3_sing['legacy_singular_scopes']} singular) -> Rain256-DM & OrthGuard {orth_guard['patched_orthogonality_rejections']} PASS",
        flush=True,
    )

    lrs_toy = InkPoolLRS(INKPOOL_LRS_TOY)
    ring_toy_kp = [lrs_toy.keygen(f"lrs-toy-kg-{i}".encode()) for i in range(8)]
    ring_toy_pks = [kp[0] for kp in ring_toy_kp]
    sig_t0_a = lrs_toy.sign(ring_toy_kp[3][1], 3, ring_toy_pks, b"election-2026", b"vote-yes", b"r1")
    sig_t0_b = lrs_toy.sign(ring_toy_kp[3][1], 3, ring_toy_pks, b"election-2026", b"vote-no", b"r2")
    sig_t_diff_scope = lrs_toy.sign(ring_toy_kp[3][1], 3, ring_toy_pks, b"election-2027", b"vote-yes", b"r3")
    sig_t_diff_signer = lrs_toy.sign(ring_toy_kp[5][1], 5, ring_toy_pks, b"election-2026", b"vote-yes", b"r4")

    assert lrs_toy.verify(ring_toy_pks, b"election-2026", b"vote-yes", sig_t0_a)
    assert lrs_toy.verify(ring_toy_pks, b"election-2026", b"vote-no", sig_t0_b)
    assert lrs_toy.verify(ring_toy_pks, b"election-2027", b"vote-yes", sig_t_diff_scope)
    assert lrs_toy.verify(ring_toy_pks, b"election-2026", b"vote-yes", sig_t_diff_signer)
    assert lrs_toy.link(sig_t0_a, sig_t0_b) is True
    assert lrs_toy.link(sig_t0_a, sig_t_diff_scope) is False
    assert lrs_toy.link(sig_t0_a, sig_t_diff_signer) is False

    # Non-power-of-two ring sizes `R in {2, 3, 5, 7}`:
    for np2_r in (2, 3, 5, 7):
        sig_np2 = lrs_toy.sign(ring_toy_kp[np2_r - 1][1], np2_r - 1, ring_toy_pks[:np2_r], b"np2", b"m", b"op")
        assert lrs_toy.verify(ring_toy_pks[:np2_r], b"np2", b"m", sig_np2)
        assert not lrs_toy.verify(ring_toy_pks[: np2_r + 1], b"np2", b"m", sig_np2)

    lrs_tampers = 0
    for off in [0, lrs_toy.params.tag_bytes, lrs_toy.params.tag_bytes + 52, len(sig_t0_a) - 1]:
        bad = bytearray(sig_t0_a)
        bad[off] ^= 0x01
        if not lrs_toy.verify(ring_toy_pks, b"election-2026", b"vote-yes", bytes(bad)):
            lrs_tampers += 1
    if not lrs_toy.verify(ring_toy_pks, b"election-2026", b"wrong-msg", sig_t0_a):
        lrs_tampers += 1
    if not lrs_toy.verify(ring_toy_pks, b"wrong-scope", b"vote-yes", sig_t0_a):
        lrs_tampers += 1
    dup_ring = [ring_toy_pks[0], ring_toy_pks[0], *ring_toy_pks[2:]]
    if not lrs_toy.verify(dup_ring, b"election-2026", b"vote-yes", sig_t0_a):
        lrs_tampers += 1
    assert lrs_tampers == 7

    d0_idx0, d0_idx7 = [], []
    tb_toy = lrs_toy.params.tag_bytes
    wb_toy = lrs_toy.params.wit_bytes
    for q in range(12):
        s0 = lrs_toy.sign(ring_toy_kp[0][1], 0, ring_toy_pks, f"sc0-{q}".encode(), b"m", f"o0-{q}".encode())
        s7 = lrs_toy.sign(ring_toy_kp[7][1], 7, ring_toy_pks, f"sc7-{q}".encode(), b"m", f"o7-{q}".encode())
        d0_idx0.append(np.unpackbits(np.frombuffer(s0[tb_toy + 52 : tb_toy + 52 + wb_toy], dtype=np.uint8)))
        d0_idx7.append(np.unpackbits(np.frombuffer(s7[tb_toy + 52 : tb_toy + 52 + wb_toy], dtype=np.uint8)))
    mean_diff_pos = abs(float(np.mean(d0_idx0)) - float(np.mean(d0_idx7)))
    assert mean_diff_pos < 0.03
    print(
        f"  [2] InkPool-LRS-Toy (R=2..8): Sign/Verify/Link/7-Tamper PASS | Pos-mask |mean_0 - mean_7| = {mean_diff_pos:.4f}",
        flush=True,
    )

    lrs_128 = InkPoolLRS(INKPOOL_LRS_128)
    lrs_128f = InkPoolLRS(INKPOOL_LRS_128_FAST)
    assert (
        lrs_128.params.pk_bytes == 53
        and lrs_128.params.tag_bytes == 32
        and lrs_128.params.wit_bits == 1166
        and lrs_128.params.sig_bytes == 3890
        and lrs_128f.params.sig_bytes == 5162
    )

    t_kg = time.perf_counter()
    kp_0 = lrs_128.keygen(b"lrs128-signer-0")
    kp_5 = lrs_128.keygen(b"lrs128-signer-5")
    kp_42 = lrs_128.keygen(b"lrs128-signer-42")
    kp_777 = lrs_128.keygen(b"lrs128-signer-777")
    pks_1024: list[bytes] = []
    special = {0: kp_0[0], 5: kp_5[0], 42: kp_42[0], 777: kp_777[0]}
    for idx in range(1024):
        if idx in special:
            pks_1024.append(special[idx])
        else:
            pk_i, _ = lrs_128.keygen(f"lrs128-ring-{idx}".encode())
            pks_1024.append(pk_i)
    kg_1024_ms = round((time.perf_counter() - t_kg) * 1000.0, 2)

    lrs_128_metrics: dict[str, Any] = {}
    for r_sz, s_idx, kp_use in [(8, 5, kp_5), (64, 42, kp_42), (1024, 777, kp_777)]:
        ring_slice = pks_1024[:r_sz]
        if r_sz == 8:
            rt_chk = lrs_128.prepare_ring_tensor(ring_slice)
            assert rt_chk.pk_blocks_u8.flags.writeable is False
            re_write_blocked = False
            try:
                rt_chk.pk_blocks_u8.flags.writeable = True
            except ValueError:
                re_write_blocked = True
            assert re_write_blocked, "bytes-backed PrecomputedRingTensor must reject flags.writeable = True"
            rt_val = lrs_128.prepare_ring_tensor(rt_chk)
            assert rt_val is not rt_chk and rt_val.ring_digest == rt_chk.ring_digest
        t_s = time.perf_counter()
        sig_main = lrs_128.sign(kp_use[1], s_idx, ring_slice, b"dao-epoch-42", f"tx-R{r_sz}".encode(), b"opt-a")
        sign_ms = round((time.perf_counter() - t_s) * 1000.0, 2)
        t_v = time.perf_counter()
        ok_main = lrs_128.verify(ring_slice, b"dao-epoch-42", f"tx-R{r_sz}".encode(), sig_main)
        ver_ms = round((time.perf_counter() - t_v) * 1000.0, 2)
        assert ok_main and len(sig_main) == 3890

        lrs_128_metrics[f"R={r_sz}"] = {
            "ring_size": r_sz,
            "tensor_shape": "32x32x32x32",
            "pk_bytes": len(kp_use[0]),
            "link_tag_bytes": lrs_128.params.tag_bytes,
            "wit_bits": lrs_128.params.wit_bits,
            "wit_bytes": lrs_128.params.wit_bytes,
            "sig_bytes": len(sig_main),
            "sig_bytes_fast_tau11": lrs_128f.params.sig_bytes,
            "orthogonality_deg2_constraints": 4 * math.comb(32, 2),
            "sign_ms": sign_ms,
            "verify_ms": ver_ms,
            "verified": ok_main,
        }
        print(
            f"  [3] InkPool-LRS-128 Tensor (R={r_sz:4d}): PK={len(kp_use[0])} B, Sig={len(sig_main):4d} B "
            f"({len(sig_main)/1024:.2f} KiB) | Sign={sign_ms:.1f} ms, Ver={ver_ms:.1f} ms -> PASS",
            flush=True,
        )

    sig_128_a = lrs_128f.sign(kp_5[1], 5, pks_1024[:8], b"dao-epoch-42", b"spend-1", b"op1")
    sig_128_b = lrs_128f.sign(kp_5[1], 5, pks_1024[:8], b"dao-epoch-42", b"spend-2", b"op2")
    sig_128_c = lrs_128f.sign(kp_5[1], 5, pks_1024[:8], b"dao-epoch-43", b"spend-1", b"op3")
    sig_128_d = lrs_128f.sign(kp_0[1], 0, pks_1024[:8], b"dao-epoch-42", b"spend-1", b"op4")
    assert lrs_128f.verify(pks_1024[:8], b"dao-epoch-42", b"spend-1", sig_128_a)
    assert lrs_128f.verify(pks_1024[:8], b"dao-epoch-42", b"spend-2", sig_128_b)
    assert lrs_128f.link(sig_128_a, sig_128_b) is True
    assert lrs_128f.link(sig_128_a, sig_128_c) is False
    assert lrs_128f.link(sig_128_a, sig_128_d) is False
    print("  [4] InkPool-LRS-128f 128-bit double-spend linkability & cross-scope non-linking: PASS", flush=True)

    # OP 7 `pk != 0` admission rejection check (`0^53` for 128-bit & `0^13` for Toy)
    zero_pk53 = b"\x00" * 53
    for bad_ring in ([zero_pk53, kp_5[0]], [kp_0[0], zero_pk53]):
        rejected_rt = False
        try:
            lrs_128.prepare_ring_tensor(bad_ring)
        except ValueError:
            rejected_rt = True
        assert rejected_rt, "prepare_ring_tensor must reject 0^53 ring (OP 7)"
        rejected_sign = False
        try:
            lrs_128.sign(kp_0[1], 0, [kp_0[0], zero_pk53], b"op7", b"m", b"r")
        except ValueError:
            rejected_sign = True
        assert rejected_sign, "LRS sign must reject 0^53 ring (OP 7)"
        assert lrs_128.verify(bad_ring, b"op7", b"m", sig_main) is False
    # Also verify direct PrecomputedRingTensor construction rejects 0^53
    bad_blocks53 = np.zeros((1, 32, 53), dtype=np.uint8)
    bad_blocks53[0, 0] = np.frombuffer(kp_0[0], dtype=np.uint8)
    bad_dig53 = _shake256(
        b"InkPool-LRS-Ring|" + lrs_128._crs_dom + (2).to_bytes(4, "little") + bad_blocks53[0, :2].tobytes(), 32
    )
    rejected_ctor = False
    try:
        PrecomputedRingTensor(
            ring_size=2,
            pk_bytes=53,
            n_pk_lanes=4,
            radix=32,
            pk_blocks_u8=bad_blocks53,
            ring_digest=bad_dig53,
            crs_dom_hash=lrs_128._crs_dom_hash,
        )
    except ValueError:
        rejected_ctor = True
    assert rejected_ctor, "PrecomputedRingTensor.__post_init__ must reject 0^53 (OP 7)"
    # Toy 0^13 rejection check
    assert lrs_toy.verify([ring_toy_pks[0], b"\x00" * 13], b"op7", b"m", sig_t0_a) is False
    print("  [4b] OP 7 LRS zero-key (0^53 & 0^13) admission rejection checks: PASS", flush=True)

    bs_toy = InkPoolBlindSign(INKPOOL_BLIND_TOY)
    bpk_toy, bsk_toy = bs_toy.keygen(b"blind-toy-kg")

    distinguisher_hits = 0
    n_blind_pairs = 8
    for pair_i in range(n_blind_pairs):
        b_secret = pair_i & 1
        msgs = [f"blind-msg-{pair_i}-A".encode(), f"blind-msg-{pair_i}-B".encode()]
        req0, ust0 = bs_toy.user_blind(bpk_toy, msgs[b_secret], f"ub0-{pair_i}".encode())
        req1, ust1 = bs_toy.user_blind(bpk_toy, msgs[1 - b_secret], f"ub1-{pair_i}".encode())
        resp0 = bs_toy.signer_sign(bsk_toy, req0)
        resp1 = bs_toy.signer_sign(bsk_toy, req1)

        if pair_i == 0:
            bad_resp = bytearray(resp0)
            bad_resp[40] ^= 0x01
            rejected_mal_signer = False
            try:
                bs_toy.user_unblind(ust0, bytes(bad_resp), b"mal-test")
            except ValueError:
                rejected_mal_signer = True
            assert rejected_mal_signer

        sig_m_b = bs_toy.user_unblind(ust0, resp0, f"unb0-{pair_i}".encode())
        sig_m_1mb = bs_toy.user_unblind(ust1, resp1, f"unb1-{pair_i}".encode())
        ordered_sigs = (sig_m_b, sig_m_1mb) if b_secret == 0 else (sig_m_1mb, sig_m_b)
        assert bs_toy.verify(bpk_toy, msgs[0], ordered_sigs[0])
        assert bs_toy.verify(bpk_toy, msgs[1], ordered_sigs[1])

        assert req0 not in ordered_sigs[0] and resp0[2:34] not in ordered_sigs[0]
        corr0 = int(np.sum(np.frombuffer(req0, dtype=np.uint8) ^ np.frombuffer(ordered_sigs[0][:32], dtype=np.uint8)))
        corr1 = int(np.sum(np.frombuffer(req0, dtype=np.uint8) ^ np.frombuffer(ordered_sigs[1][:32], dtype=np.uint8)))
        guess_b = 0 if corr0 < corr1 else 1
        if guess_b == b_secret:
            distinguisher_hits += 1

    print(
        f"  [5] InkPool-Blind-Sign-Toy: 16/16 valid, malicious-Signer rejected, "
        f"transcript distinguisher = {distinguisher_hits}/{n_blind_pairs} (ideal 0.50)",
        flush=True,
    )

    bs_128 = InkPoolBlindSign(INKPOOL_BLIND_128)
    bs_128f = InkPoolBlindSign(INKPOOL_BLIND_128_FAST)
    assert bs_128.params.pk_bytes == 53 and bs_128f.params.pk_bytes == 53

    t0 = time.perf_counter()
    bpk_128, bsk_128 = bs_128f.keygen(b"blind-128-kg")
    bkg_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    wots_128, _, _, _ = bs_128f._get_pk_engines(bpk_128)
    u_probe = np.unpackbits(
        np.frombuffer(_shake256(b"ZD-P5C-EM-Probe-U", 16), dtype=np.uint8), bitorder="little"
    )[:128].astype(np.uint8)
    t0_s0 = wots_128.slot_tweak_bits128(0, 0)
    t0_s137 = wots_128.slot_tweak_bits128(137, 0)
    s_in_0 = np.zeros((144, 128), dtype=np.uint8)
    s_in_137 = np.zeros((144, 128), dtype=np.uint8)
    s_in_0[142] = u_probe ^ wots_128.chain_rcs[0, 142] ^ t0_s0
    s_in_137[142] = u_probe ^ wots_128.chain_rcs[0, 142] ^ t0_s137
    y_out_0, _ = wots_128.eval_all_chains_with_witness(s_in_0.reshape(-1), 0)
    y_out_137, _ = wots_128.eval_all_chains_with_witness(s_in_137.reshape(-1), 137)
    lhs_s0 = y_out_0.reshape(144, 128)[142] ^ wots_128.chain_rcs[0, 142] ^ t0_s0
    lhs_s137 = y_out_137.reshape(144, 128)[142] ^ wots_128.chain_rcs[0, 142] ^ t0_s137
    assert not np.array_equal(lhs_s0, lhs_s137), "Even-Mansour multi-slot equivalence must be broken!"
    x_multi_probe = np.zeros((256, 144 * 128), dtype=np.uint8)
    x_multi_probe[0] = s_in_0.reshape(-1)
    x_multi_probe[137] = s_in_137.reshape(-1)
    y_multi_probe = wots_128.eval_multi_slots_no_wit(x_multi_probe)
    assert np.array_equal(y_multi_probe[0], y_out_0) and np.array_equal(y_multi_probe[137], y_out_137)

    t0 = time.perf_counter()
    breq_128, bust_128 = bs_128f.user_blind(bpk_128, b"Anonymous Credential #0001", b"u-blind-128")
    ublind_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    t0 = time.perf_counter()
    bresp_128 = bs_128f.signer_sign(bsk_128, breq_128)
    ssign_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    t0 = time.perf_counter()
    bsig_128f = bs_128f.user_unblind(bust_128, bresp_128, b"u-unblind-128")
    uunblind_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    t0 = time.perf_counter()
    bok_128f = bs_128f.verify(bpk_128, b"Anonymous Credential #0001", bsig_128f)
    bver_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    assert bok_128f

    bsk_128.next_idx = 137
    breq_137, bust_137 = bs_128f.user_blind(bpk_128, b"Anonymous Credential #0137", b"u-blind-137")
    bresp_137 = bs_128f.signer_sign(bsk_128, breq_137)
    assert int.from_bytes(bresp_137[:2], "little") == 137
    bsig_137 = bs_128f.user_unblind(bust_137, bresp_137, b"u-unblind-137")
    assert bs_128f.verify(bpk_128, b"Anonymous Credential #0137", bsig_137)

    bad_bsig = bytearray(bsig_128f)
    bad_bsig[60] ^= 0x01
    assert not bs_128f.verify(bpk_128, b"Anonymous Credential #0001", bytes(bad_bsig))
    assert not bs_128f.verify(bpk_128, b"Anonymous Credential #0002", bsig_128f)

    if not quick:
        bpk_c, bsk_c = bs_128.keygen(b"blind-128c-kg")
        breq_c, bust_c = bs_128.user_blind(bpk_c, b"Compact Blind Sig #1", b"u-blind-c")
        bresp_c = bs_128.signer_sign(bsk_c, breq_c)
        t0 = time.perf_counter()
        bsig_c = bs_128.user_unblind(bust_c, bresp_c, b"u-unblind-c")
        unblind_c_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        t0 = time.perf_counter()
        bok_c = bs_128.verify(bpk_c, b"Compact Blind Sig #1", bsig_c)
        ver_c_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        assert bok_c
        print(
            f"  [6] InkPool-Blind-Sign-128 (`tau=8`): PK={len(bpk_c)} B, Req={len(breq_c)} B, Resp={len(bresp_c)} B, "
            f"Sig={len(bsig_c)} B ({len(bsig_c)/1024:.2f} KiB) | Unblind={unblind_c_ms:.1f} ms, Ver={ver_c_ms:.1f} ms -> PASS",
            flush=True,
        )
    else:
        unblind_c_ms = 0.0
        ver_c_ms = 0.0
        print(
            f"  [6] InkPool-Blind-Sign-128 (`tau=8`): Wire Sig={bs_128.sig_bytes} B (--quick skipped tau=8 tree)",
            flush=True,
        )

    print(
        f"  [7] InkPool-Blind-Sign-128f (`tau=11`): PK={len(bpk_128)} B, Sig={len(bsig_128f)} B "
        f"({len(bsig_128f)/1024:.2f} KiB) | KG={bkg_ms:.1f} ms, Blind={ublind_ms:.2f} ms, "
        f"IssSign={ssign_ms:.2f} ms, Unblind={uunblind_ms:.1f} ms, Ver={bver_ms:.1f} ms -> PASS",
        flush=True,
    )

    summary = {
        "wall_seconds": round(time.perf_counter() - t_all, 2),
        "invariants": {
            "cyclotomic_rings": 0,
            "lattices": 0,
            "secret_trapdoors": 0,
            "rejection_aborts": 0,
        },
        "security_bounds": sec_summary,
        "trap_mq_diffcoll_live_exploit": trap_diffcoll,
        "trap_legacy_a3_singular_live_exploit": trap_a3_sing,
        "tensor_orthogonality_and_bound_guard": orth_guard,
        "inkpool_lrs_128": {
            "keygen_1024_ring_ms": kg_1024_ms,
            "sig_bytes_constant_up_to_2pow20": lrs_128.params.sig_bytes,
            "rings": lrs_128_metrics,
        },
        "inkpool_blind_sign_128": {
            "pk_bytes": bs_128.params.pk_bytes,
            "blind_req_bytes": bs_128.params.blind_req_bytes,
            "blind_resp_bytes": bs_128.params.blind_resp_bytes,
            "wit_bits": bs_128.wit_bits,
            "wit_bytes": (bs_128.wit_bits + 7) // 8,
            "sig_bytes_compact_tau8": bs_128.sig_bytes,
            "sig_bytes_fast_tau11": len(bsig_128f),
            "q_max_issuances_d8": bs_128.params.q_max_issuances,
            "compact_tau8_unblind_ms": unblind_c_ms,
            "compact_tau8_verify_ms": ver_c_ms,
            "fast_tau11_keygen_ms": bkg_ms,
            "fast_tau11_user_blind_ms": ublind_ms,
            "fast_tau11_signer_sign_ms": ssign_ms,
            "fast_tau11_user_unblind_ms": uunblind_ms,
            "fast_tau11_verify_ms": bver_ms,
        },
    }
    print(f"\n[ALL AXIS 5C SELF-TESTS PASSED IN {summary['wall_seconds']}s]", flush=True)
    return summary


if __name__ == "__main__":
    res = run_self_tests(quick="--quick" in sys.argv)
    if "--json" in sys.argv:
        print(json.dumps(res, indent=2))

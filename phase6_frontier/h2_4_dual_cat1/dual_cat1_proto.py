#!/usr/bin/env python3
"""
InkPool / Aliquot Phase 6 — Priority Prototype `H2.4` (`Aliquot-v6-Dual-Cat1`)
& Empirical Falsification Probe `H2.1` (KeyGen-Certified l2 Operator Norm `kappa`).

Owned by: `@theorist-5b` (Axis 5B / Track H2 Theorist)

Strict Charter Invariants Preserved:
  - ZERO algebraic / cyclic / cyclotomic / polynomial quotient rings (`0` ideal rings).
  - ZERO secret trapdoors.
  - Exact deterministic `DFR = 0` on BOTH axes (LWR `16,367 < 16,384` margin `17`;
    Rank `r <= 74 <= t_gab = 74` over trinomial `F_{2^151} = F_2[X]/(X^151 + X^3 + 1)`).
  - 4-Oracle Survival (`O_Abelian`, `O_SVP`, `O_CodeAlg`, `O_RankAlg`) under NIST Category 1
    (AES-128 Grover gate equivalence, matching FrodoKEM-640's 128-bit payload convention;
    literal Q128 query-count QROM remains served by Phase 5 `Aliquot-v5-Dual-Balanced-128`
    at `49,872 B`).
  - Suite-ID bound KDF & transcript domains across all Dual-Cat1 profiles (closes Phase 5
    cross-profile `z_rej` seed-reuse finding).

Verified Wire Budgets (`Aliquot-v6-Dual-Cat1`, 128-bit per-leg payload split):
  - `Aliquot-v6-Dual-Cat1-LowPK`:    LWR `4x8` (`6,640 / 13,248 B`) + Rank-Bal (`8,337 / 15,007 B`)
                                     => **`PK = 14,977 B` (`< 15 KB`!), `CT = 28,255 B`, `Sum = 43,232 B`**
                                        (`-13.31%` vs Phase 5 `49,872 B`, `-33.51%` vs Phase 4 `65,021 B`!)
  - `Aliquot-v6-Dual-Cat1-Balanced`: LWR `6x6` (`9,944 / 9,948 B`) + Rank-Bal (`8,337 / 15,007 B`)
                                     => **`PK = 18,281 B`, `CT = 24,955 B`, `Sum = 43,236 B`**
  - `Aliquot-v6-Dual-Cat1-Toy`:      LWR `4x8` (`800 / 1,568 B`) + Rank-Toy (`304 / 396 B`)
                                     => `PK = 1,104 B`, `CT = 1,964 B`, `Sum = 3,068 B`

Usage:
  python phase6_frontier/h2_4_dual_cat1/dual_cat1_proto.py            # Run full audit & write results/phase6_h2_4_dual_cat1.json
  python phase6_frontier/h2_4_dual_cat1/dual_cat1_proto.py --no-write # Run full audit without overwriting JSON
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import math
import os
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
P5_ANALYSIS = WORKSPACE_ROOT / "phase5_horizon" / "analysis"
if str(P5_ANALYSIS) not in sys.path:
    sys.path.insert(0, str(P5_ANALYSIS))

from axis5b_kem_design import (  # noqa: E402
    ALIQUOT_LWR_V5_BAL_128,
    ALIQUOT_RANK_V5_BAL_128,
    ALIQUOT_RANK_V5_TOY,
    ALIQUOT_RANK_V7_BAL_LANE4,
    AliquotLWRv5KEM,
    AliquotLWRv5Params,
    AliquotRankv5KEM,
    AliquotRankv5Params,
    _pack_fixed_bits_u32,
    _unpack_fixed_bits_checked,
    _unpack_fixed_bits_u32,
    rank_sampler_bad_event_stats,
    verify_adversarial_worst_case_dfr0_lwr,
)


def _shake256(data: bytes, length: int) -> bytes:
    return hashlib.shake_256(data).digest(length)


def _shake256_hex(data: bytes, length: int = 32) -> str:
    return hashlib.shake_256(data).hexdigest(length)


# ============================================================================
# PART 1: AXIS 1 — `Aliquot-LWR-v6-Cat1` (128-BIT = 32-NIBBLE PAYLOAD, DFR=0)
# ============================================================================

# Toy Cat-1 LWR Leg (`4x8`, 32 nibbles = 128 bits exact! PK=32+768=800 B, CT=1536+32=1,568 B)
# Exact DFR=0: s=8, log_q=15, log_pv=8 -> s_v=256 -> err_4q = 2*7*272 + 255 = 4,063 < 4,096 (margin 33 exact!)
ALIQUOT_LWR_V6_CAT1_TOY = AliquotLWRv5Params(
    name="Aliquot-LWR-v6-Cat1-Toy",
    n=128,
    log_q=15,
    log_p=12,
    log_pv=8,
    b_bits=4,
    nbar_a=4,
    nbar_b=8,
    h1=70,
    h2=24,
    h3=6,
)

# Primary Low-PK Cat-1 LWR Leg (`4x8`, 32 nibbles = 128 bits exact, 0 spare bits, 0 tail nibbles!):
# PK = 32 + 944*4*14/8 = 6,640 B; CT = 8*944*14/8 + 32 = 13,248 B; Sum = 19,888 B!
ALIQUOT_LWR_V6_CAT1_LOWPK_128 = AliquotLWRv5Params(
    name="Aliquot-LWR-v6-Cat1-LowPK-128",
    n=944,
    log_q=17,
    log_p=14,
    log_pv=8,
    b_bits=4,
    nbar_a=4,
    nbar_b=8,
    h1=299,
    h2=87,
    h3=25,     # L1 = 548 -> err_4q = 16,367 < 16,384 (margin 17 exact!)
)

# Balanced Cat-1 LWR Leg (`6x6`, 32 payload nibbles + 4 canonical zero-padded tail nibbles, 0 spare bits!):
# PK = 32 + 944*6*14/8 = 9,944 B; CT = 6*944*14/8 + 36 = 9,948 B; Sum = 19,892 B!
ALIQUOT_LWR_V6_CAT1_BAL_128 = AliquotLWRv5Params(
    name="Aliquot-LWR-v6-Cat1-Bal-128",
    n=944,
    log_q=17,
    log_p=14,
    log_pv=8,
    b_bits=4,
    nbar_a=6,
    nbar_b=6,
    h1=299,
    h2=87,
    h3=25,     # L1 = 548 -> err_4q = 16,367 < 16,384 (margin 17 exact!)
)


class AliquotLWRv6Cat1KEM(AliquotLWRv5KEM):
    """
    128-bit payload (`32`-nibble) LWR-v6 leg reusing the exact Phase 5 `AliquotLWRv5KEM`
    unstructured matrix expansion, CT-sort 3-tier Discrete-Laplace shell sampler, and
    unbiased Z_{4q} midpoint-centered rounding (`16,367 < 16,384`, exact `DFR = 0`).
    """

    def __init__(self, params: AliquotLWRv5Params) -> None:
        cat1_dfr0_ok = (
            params.worst_case_err_4q < params.threshold_4q
            and params.h1 + params.h2 + params.h3 <= params.n
            and params.b_bits == 4
            and params.nbar_a * params.nbar_b * params.b_bits >= 128
        )
        if not cat1_dfr0_ok:
            raise ValueError(f"Invalid Cat-1 LWR parameters: {params.name}")
        self.params = params

    def _encode_m16_to_symbols(self, m16: bytes) -> np.ndarray:
        """Map 128-bit `m16` into `(nbar_b, nbar_a)` 4-bit nibbles (0-padded past 32 nibbles)."""
        p = self.params
        assert len(m16) == 16
        raw = np.frombuffer(m16, dtype=np.uint8)
        nibs = np.empty(32, dtype=np.int64)
        nibs[0::2] = raw & 0x0F
        nibs[1::2] = (raw >> 4) & 0x0F
        total = p.nbar_b * p.nbar_a
        out = np.zeros(total, dtype=np.int64)
        out[:32] = nibs
        return out.reshape(p.nbar_b, p.nbar_a)

    def _decode_symbols_to_m16(self, syms: np.ndarray) -> tuple[bytes, bool]:
        """Decode `(nbar_b, nbar_a)` nibbles -> `(m16, tail_all_zero)`."""
        flat = syms.reshape(-1).astype(np.uint8)
        payload = flat[:32]
        out = (payload[0::2] & 0x0F) | ((payload[1::2] & 0x0F) << 4)
        tail_zero = bool(np.all(flat[32:] == 0))
        return out.tobytes(), tail_zero

    def pke_encrypt_m16(self, pk: bytes, m16: bytes, theta: bytes) -> bytes:
        p = self.params
        seed_a = pk[:32]
        b_mat = _unpack_fixed_bits_u32(pk[32:], p.log_p, (p.n, p.nbar_a))
        a_mat = self._expand_matrix_a(seed_a)
        r_mat = self._sample_r(theta)

        ra_mod_q = np.rint(r_mat.astype(np.float64) @ a_mat.astype(np.float64)).astype(np.int64) & (p.q - 1)
        u_mat = ra_mod_q >> (p.log_q - p.log_p)

        rb_prod = np.rint(r_mat.astype(np.float64) @ b_mat.astype(np.float64)).astype(np.int64)
        c_r = np.sum(r_mat, axis=1, keepdims=True)
        mask_2q = (2 * p.q) - 1
        w_2q = (2 * p.scale_s * rb_prod + (p.scale_s - 1) * c_r) & mask_2q

        msg_syms = self._encode_m16_to_symbols(m16)
        msg_step_2q = (2 * p.q) >> p.b_bits
        v_shift = (p.log_q + 1) - p.log_pv
        v_mat = ((w_2q + msg_syms * msg_step_2q) & mask_2q) >> v_shift

        ct = _pack_fixed_bits_u32(u_mat, p.log_p) + _pack_fixed_bits_u32(v_mat, p.log_pv)
        assert len(ct) == p.ct_bytes
        return ct

    def pke_decrypt_m16(self, seed_s: bytes, ct: bytes) -> tuple[bytes, bool]:
        p = self.params
        u_mat = _unpack_fixed_bits_u32(ct[: p.u_bytes], p.log_p, (p.nbar_b, p.n))
        v_mat = _unpack_fixed_bits_u32(ct[p.u_bytes :], p.log_pv, (p.nbar_b, p.nbar_a))
        s_mat = self._sample_s(seed_s)

        us_prod = np.rint(u_mat.astype(np.float64) @ s_mat.astype(np.float64)).astype(np.int64)
        c_s = np.sum(s_mat, axis=0, keepdims=True)
        mask_2q = (2 * p.q) - 1
        u_2q = (2 * p.scale_s * us_prod + (p.scale_s - 1) * c_s) & mask_2q

        s_v = (2 * p.q) >> p.log_pv
        mask_4q = (4 * p.q) - 1
        d_4q = (2 * s_v * v_mat + (s_v - 1) - 2 * u_2q) & mask_4q

        half_step_4q = (2 * p.q) >> p.b_bits
        dec_shift = (p.log_q + 2) - p.b_bits
        m_hat = ((d_4q + half_step_4q) & mask_4q) >> dec_shift
        return self._decode_symbols_to_m16(m_hat)


# ============================================================================
# PART 2: `Aliquot-v6-Dual-Cat1` (SUITE-ID BOUND 128-BIT SPLIT FO-CCA2 KEM)
# ============================================================================

@dataclass(frozen=True)
class AliquotV6DualCat1Params:
    name: str
    lwr: AliquotLWRv5Params
    rank: AliquotRankv5Params

    @property
    def suite_id(self) -> bytes:
        return self.name.encode("ascii")

    @property
    def pk_bytes(self) -> int:
        return self.lwr.pk_bytes + self.rank.pk_bytes

    @property
    def sk_bytes(self) -> int:
        # seed_s(32) + seed_alice(32) + z_rej(32) + h_pk(32) + pk
        return 128 + self.pk_bytes

    @property
    def ct_bytes(self) -> int:
        return self.lwr.ct_bytes + self.rank.ct_bytes

    @property
    def pk_plus_ct_bytes(self) -> int:
        return self.pk_bytes + self.ct_bytes


ALIQUOT_V6_DUAL_CAT1_TOY = AliquotV6DualCat1Params(
    "Aliquot-v6-Dual-Cat1-Toy",
    ALIQUOT_LWR_V6_CAT1_TOY,
    ALIQUOT_RANK_V5_TOY,
)

# Primary Low-PK Cat-1 Profile: PK = 14,977 B (< 15 KB!), CT = 28,255 B, Sum = 43,232 B (-13.31% vs P5 49,872 B!)
ALIQUOT_V6_DUAL_CAT1_LOWPK = AliquotV6DualCat1Params(
    "Aliquot-v6-Dual-Cat1-LowPK",
    ALIQUOT_LWR_V6_CAT1_LOWPK_128,
    ALIQUOT_RANK_V5_BAL_128,
)

# Balanced Cat-1 Profile: PK = 18,281 B, CT = 24,955 B, Sum = 43,236 B (-13.30% vs P5 49,872 B!)
ALIQUOT_V6_DUAL_CAT1_BALANCED = AliquotV6DualCat1Params(
    "Aliquot-v6-Dual-Cat1-Balanced",
    ALIQUOT_LWR_V6_CAT1_BAL_128,
    ALIQUOT_RANK_V5_BAL_128,
)

# Wave 2 Track 7E Hardened Cat-1 Profiles (LWR-v6-Cat1 + Rank-v7-Bal-Lane4 `DFR=0` `32,470 B`):
ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED = AliquotV6DualCat1Params(
    "Aliquot-v7-Dual-Cat1-LowPK-Hardened",
    ALIQUOT_LWR_V6_CAT1_LOWPK_128,
    ALIQUOT_RANK_V7_BAL_LANE4,
)

ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED = AliquotV6DualCat1Params(
    "Aliquot-v7-Dual-Cat1-Balanced-Hardened",
    ALIQUOT_LWR_V6_CAT1_BAL_128,
    ALIQUOT_RANK_V7_BAL_LANE4,
)

ALIQUOT_V6_DUAL_CAT1_SETS: dict[str, AliquotV6DualCat1Params] = {
    p.name: p
    for p in (
        ALIQUOT_V6_DUAL_CAT1_TOY,
        ALIQUOT_V6_DUAL_CAT1_LOWPK,
        ALIQUOT_V6_DUAL_CAT1_BALANCED,
        ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED,
        ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED,
    )
}


class AliquotV6DualCat1KEM:
    """
    Phase 6 `H2.4` (`Aliquot-v6-Dual-Cat1`):
      - 0 ideal/cyclotomic rings, 0 secret trapdoors, exact deterministic `DFR = 0` on both legs.
      - 128-bit per-leg payload split (`m1` in Leg 1 LWR, `m2` in Leg 2 Rank with `mu32 = m2 || 0^16`,
        algebraically identical to `Gab[150, 1]` while 100% reusing Phase 5's `AliquotRankV5Kem`!).
      - Suite-ID bound KDF & transcript domains (`AliquotV6Cat1-<Tag>|<suite_id>|...`) eliminating
        cross-profile `z_rej` reuse even under identical root seeds.
      - Targets **NIST Category 1** (AES-128 Grover gate equivalence, matching FrodoKEM-640);
        for literal `2^128` QROM query-count security under single-oracle compromise, retain
        Phase 5 `Aliquot-v5-Dual-Balanced-128` (`49,872 B`, 256-bit per-leg payloads).
    """

    def __init__(
        self,
        params: AliquotV6DualCat1Params | str = ALIQUOT_V6_DUAL_CAT1_LOWPK,
        use_bitsliced_decoder: bool = False,
    ) -> None:
        if isinstance(params, str):
            params = ALIQUOT_V6_DUAL_CAT1_SETS[params]
        self.params = params
        self.leg_lwr = AliquotLWRv6Cat1KEM(params.lwr)
        self.leg_rank = AliquotRankv5KEM(params.rank, use_bitsliced_decoder=use_bitsliced_decoder)

    def _dom(self, tag: bytes) -> bytes:
        return b"AliquotV6Cat1-" + tag + b"|" + self.params.suite_id + b"|"

    def keygen(self, seed: bytes | None = None) -> tuple[bytes, bytes]:
        raw = os.urandom(32) if seed is None else _shake256(self._dom(b"Seed") + seed, 32)
        exp = _shake256(self._dom(b"KG") + raw, 160)
        seed_a1, seed_s, seed_a2, seed_alice, z_rej = (
            exp[0:32], exp[32:64], exp[64:96], exp[96:128], exp[128:160]
        )
        pk1 = self.leg_lwr.pke_keygen(seed_a1, seed_s)
        pk2 = self.leg_rank.pke_keygen(seed_a2, seed_alice)
        pk = pk1 + pk2
        assert len(pk) == self.params.pk_bytes
        h_pk = _shake256(self._dom(b"PK") + pk, 32)
        sk = seed_s + seed_alice + z_rej + h_pk + pk
        assert len(sk) == self.params.sk_bytes
        return pk, sk

    def encaps_detailed(self, pk: bytes, seed: bytes | None = None) -> dict[str, bytes]:
        p = self.params
        if len(pk) != p.pk_bytes:
            raise ValueError(f"Expected pk length {p.pk_bytes}, got {len(pk)}")
        pk1 = pk[: p.lwr.pk_bytes]
        pk2 = pk[p.lwr.pk_bytes :]
        if _unpack_fixed_bits_checked(pk1[32:], p.lwr.log_p, (p.lwr.n, p.lwr.nbar_a)) is None:
            raise ValueError("Invalid non-canonical spare bits in LWR-leg public key")
        if self.leg_rank.field.unpack_bitstream_checked(pk2[32:], p.rank.k * p.rank.l_a) is None:
            raise ValueError("Invalid non-canonical spare bits in Rank-leg public key")

        m = os.urandom(32) if seed is None else _shake256(self._dom(b"M") + seed, 32)
        h_pk = _shake256(self._dom(b"PK") + pk, 32)
        split = _shake256(self._dom(b"Split") + h_pk + m, 32)
        m1 = split[0:16]   # 128-bit LWR share
        m2 = split[16:32]  # 128-bit Rank share

        coins = _shake256(self._dom(b"Coins") + h_pk + m1 + m2, 64)
        theta1, theta2 = coins[0:32], coins[32:64]

        ct1 = self.leg_lwr.pke_encrypt_m16(pk1, m1, theta1)
        ct2 = self.leg_rank.pke_encrypt(pk2, m2 + b"\x00" * 16, theta2)
        ct = ct1 + ct2
        assert len(ct) == p.ct_bytes
        h_ct = _shake256(self._dom(b"CT") + ct, 32)
        ss = _shake256(self._dom(b"SS") + h_pk + m1 + m2 + h_ct, 32)
        return {
            "h_pk": h_pk,
            "m1": m1,
            "m2": m2,
            "theta1": theta1,
            "theta2": theta2,
            "ct1": ct1,
            "ct2": ct2,
            "ct": ct,
            "h_ct": h_ct,
            "ss": ss,
        }

    def encaps(self, pk: bytes, seed: bytes | None = None) -> tuple[bytes, bytes]:
        d = self.encaps_detailed(pk, seed=seed)
        return d["ct"], d["ss"]

    def decaps(self, sk: bytes, ct: bytes) -> bytes:
        p = self.params
        if len(sk) != p.sk_bytes:
            raise ValueError(f"Expected sk length {p.sk_bytes}, got {len(sk)}")
        seed_s = sk[0:32]
        seed_alice = sk[32:64]
        z_rej = sk[64:96]
        h_pk = sk[96:128]
        pk = sk[128:]

        h_ct = _shake256(self._dom(b"CT") + ct, 32)
        k_rej = _shake256(self._dom(b"Rej") + z_rej + h_ct, 32)
        if len(ct) != p.ct_bytes:
            return k_rej

        pk1 = pk[: p.lwr.pk_bytes]
        pk2 = pk[p.lwr.pk_bytes :]
        ct1 = ct[: p.lwr.ct_bytes]
        ct2 = ct[p.lwr.ct_bytes :]

        m1_hat, lwr_tail_ok = self.leg_lwr.pke_decrypt_m16(seed_s, ct1)
        mu32_hat = self.leg_rank.pke_decrypt(seed_alice, ct2)
        m2_hat = mu32_hat[:16]
        rank_upper_ok = hmac.compare_digest(mu32_hat[16:], b"\x00" * 16)

        coins_hat = _shake256(self._dom(b"Coins") + h_pk + m1_hat + m2_hat, 64)
        theta1_hat, theta2_hat = coins_hat[0:32], coins_hat[32:64]

        ct1_hat = self.leg_lwr.pke_encrypt_m16(pk1, m1_hat, theta1_hat)
        ct2_hat = self.leg_rank.pke_encrypt(pk2, m2_hat + b"\x00" * 16, theta2_hat)

        ok = (
            hmac.compare_digest(ct1_hat, ct1)
            and hmac.compare_digest(ct2_hat, ct2)
            and lwr_tail_ok
            and rank_upper_ok
        )
        k_valid = _shake256(self._dom(b"SS") + h_pk + m1_hat + m2_hat + h_ct, 32)
        mask = -int(ok)
        return bytes(((kv & mask) | (kr & ~mask)) & 0xFF for kv, kr in zip(k_valid, k_rej, strict=True))


# ============================================================================
# PART 3: `H2.1` EMPIRICAL OPERATOR-NORM `kappa` FALSIFICATION PROBE (OPUS 7.4)
# ============================================================================

def _greedy_l1_shell_argmax(w: np.ndarray, h1: int, h2: int, h3: int) -> np.ndarray:
    """
    Exact maximizer of <r, w> over the 3-tier fixed-histogram L1-shell S(n; h1, h2, h3):
    assigns +-3 to the top h3 entries of |w|, +-2 to the next h2, +-1 to the next h1, 0 to rest.
    """
    n = w.shape[0]
    order = np.argsort(-np.abs(w), kind="mergesort")
    signs = np.where(w >= 0.0, 1, -1)
    r = np.zeros(n, dtype=np.int64)
    idx3 = order[:h3]
    idx2 = order[h3 : h3 + h2]
    idx1 = order[h3 + h2 : h3 + h2 + h1]
    r[idx3] = 3 * signs[idx3]
    r[idx2] = 2 * signs[idx2]
    r[idx1] = 1 * signs[idx1]
    return r


def run_h2_1_kappa_probe(n_keys: int = 20, n_restarts: int = 64, max_iters: int = 30) -> dict[str, Any]:
    """
    Executes a heuristic operator-norm probe on real `Aliquot-LWR-v5-Bal-128` keys
    (`n=944, nbar_a=8, q=2^17, p=2^14, s=8, h=(299,87,25), H=548`):
      - Side 1 (`kappa_B_lo`): feasible alternating-maximization lower estimate for
        `max_{r in S} ||r^T (2*E_B)||_2 / ((s - 1) * H * sqrt(8))`
      - Side 2 (`kappa_S_lo`): feasible alternating-maximization lower estimate for
        `max_{e in {-1,+1}^n} ||e^T S||_2 / (H * sqrt(8))`
      - Side 2 SVD upper bound (`kappa_S_svd_upper`): rigorous spectral upper bound
        `||S||_2 * sqrt(n) / (H * sqrt(8))` (using `||e||_2 = sqrt(n)`).
    Scope note (`APP-P6-H21-SHOR-SDP-OVERCLAIM` closure):
      - Separate per-side lower estimates do NOT form a joint aligned lower witness (the two
        sides' maximizers may point in different 8-D directions), and no Shor-SDP relaxation
        is solved here; the SVD upper bound (~0.6256 median) leaves values on both sides of
        0.50 mathematically open, and 8-column probes do not rule out 16/24-D geometry.
      - The defensible conclusion is `"0.0 bits/coord certified under heuristic probe"`
        (engineering deferral on lack of demonstrated gain vs certification cost, NOT a formal
        Shor-SDP impossibility proof).
    """
    t0 = time.perf_counter()
    p = ALIQUOT_LWR_V5_BAL_128
    kem = AliquotLWRv5KEM(p)
    rng = np.random.default_rng(20261129)

    denom_b = float((p.scale_s - 1) * p.l1_norm) * math.sqrt(8.0)
    denom_s = float(p.l1_norm) * math.sqrt(8.0)

    kb_list: list[float] = []
    ks_list: list[float] = []
    ks_svd_upper_list: list[float] = []
    kavg_sep_list: list[float] = []
    keff_sep_list: list[float] = []
    linf_b_ratios: list[float] = []
    linf_s_ratios: list[float] = []

    for k_idx in range(n_keys):
        seed_a = _shake256(f"H21-KappaProbe-A|{k_idx}".encode(), 32)
        seed_s = _shake256(f"H21-KappaProbe-S|{k_idx}".encode(), 32)
        a_mat = kem._expand_matrix_a(seed_a)
        s_mat = kem._sample_s(seed_s)
        as_mod_q = np.rint(a_mat.astype(np.float64) @ s_mat.astype(np.float64)).astype(np.int64) & (p.q - 1)
        rem_b = as_mod_q & (p.scale_s - 1)
        two_eb = ((p.scale_s - 1) - 2 * rem_b).astype(np.float64)  # (944, 8) in {-7,-5,-3,-1,1,3,5,7}
        s_f = s_mat.astype(np.float64)                             # (944, 8)

        # Rigorous spectral upper bound on S-side: ||S^T e||_2 <= ||S||_2 * sqrt(n)
        s_sigma_max = float(np.linalg.svd(s_f, compute_uv=False)[0])
        ks_svd_upper_list.append((s_sigma_max * math.sqrt(float(p.n))) / denom_s)

        # Single-coordinate exact l_inf ratios
        col_linf_b = []
        for j in range(8):
            r_col = _greedy_l1_shell_argmax(two_eb[:, j], p.h1, p.h2, p.h3)
            col_linf_b.append(abs(float(r_col @ two_eb[:, j])) / float((p.scale_s - 1) * p.l1_norm))
        linf_b_ratios.append(max(col_linf_b))
        linf_s_ratios.append(float(np.max(np.sum(np.abs(s_mat), axis=0))) / float(p.l1_norm))

        best_kb = 0.0
        best_ks = 0.0

        init_u = rng.standard_normal((n_restarts, 8))
        init_u /= np.linalg.norm(init_u, axis=1, keepdims=True)

        for rst in range(n_restarts):
            # Side 1: E_B
            u = init_u[rst].copy()
            prev_val = -1.0
            for _ in range(max_iters):
                w = two_eb @ u
                r_vec = _greedy_l1_shell_argmax(w, p.h1, p.h2, p.h3)
                v = two_eb.T @ r_vec.astype(np.float64)
                nv = float(np.linalg.norm(v))
                if nv <= prev_val + 1e-9:
                    break
                prev_val = nv
                u = v / nv
            if k_idx == 0 and rst == 0:
                assert int(np.sum(np.abs(r_vec))) == p.l1_norm
                assert int(np.sum(np.abs(r_vec) == 3)) == p.h3
                assert int(np.sum(np.abs(r_vec) == 2)) == p.h2
                assert int(np.sum(np.abs(r_vec) == 1)) == p.h1
            kb = prev_val / denom_b
            if kb > best_kb:
                best_kb = kb

            # Side 2: S
            u = init_u[rst].copy()
            prev_val = -1.0
            for _ in range(max_iters):
                w = s_f @ u
                e_vec = np.where(w >= 0.0, 1.0, -1.0)
                v = s_f.T @ e_vec
                nv = float(np.linalg.norm(v))
                if nv <= prev_val + 1e-9:
                    break
                prev_val = nv
                u = v / nv
            ks = prev_val / denom_s
            if ks > best_ks:
                best_ks = ks

        # Separate-side triangle midpoint (heuristic reference only, NOT a joint aligned lower witness!)
        kavg_sep = 0.5 * (best_kb + best_ks)
        keff_sep = (15344.0 * kavg_sep + 1023.0) / 16367.0
        kb_list.append(best_kb)
        ks_list.append(best_ks)
        kavg_sep_list.append(kavg_sep)
        keff_sep_list.append(keff_sep)

    def _stats(vals: list[float]) -> dict[str, float]:
        arr = np.array(vals, dtype=np.float64)
        return {
            "min": round(float(np.min(arr)), 5),
            "median": round(float(np.median(arr)), 5),
            "mean": round(float(np.mean(arr)), 5),
            "p90": round(float(np.percentile(arr, 90)), 5),
            "max": round(float(np.max(arr)), 5),
        }

    kb_st = _stats(kb_list)
    ks_st = _stats(ks_list)
    ks_svd_st = _stats(ks_svd_upper_list)
    kavg_st = _stats(kavg_sep_list)
    keff_st = _stats(keff_sep_list)

    return {
        "n_keys": n_keys,
        "n_restarts": n_restarts,
        "params": p.name,
        "block_columns_probed": 8,
        "reference_lattice_thresholds": {"E8": 0.5000, "BW16": 0.4205, "Leech24": 0.4080},
        "kappa_B_feasible_lo": kb_st,
        "kappa_S_feasible_lo": ks_st,
        "kappa_S_svd_upper_bound": ks_svd_st,
        "separate_side_triangle_midpoint_heuristic": kavg_st,
        "separate_side_with_eV_heuristic": keff_st,
        "single_coord_linf_B_max": round(float(np.mean(linf_b_ratios)), 5),
        "single_coord_linf_S_max": round(float(np.mean(linf_s_ratios)), 5),
        "certified_bits_per_coord_gain": 0.0,
        "formal_shor_sdp_solved": False,
        "formal_shor_sdp_impossibility_claimed": False,
        "verdict": "DEFERRED_0_0_BITS_PER_COORD_CERTIFIED_UNDER_HEURISTIC_PROBE",
        "scope_statement": (
            "0.0 bits/coord certified under heuristic probe; Voronoi shaping deferred on lack of "
            "demonstrated deterministic gain vs KeyGen certification complexity. Neither a formal "
            "Shor-SDP optimum nor 16/24-D impossibility is claimed."
        ),
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
    }


# ============================================================================
# PART 4: FULL SELF-VERIFICATION, PARITY VECTOR GENERATION & JSON EXPORT
# ============================================================================

def run_full_phase6_h2_audit(write_json: bool = True) -> dict[str, Any]:
    t_start = time.perf_counter()
    print("=" * 88)
    print("InkPool / Aliquot Phase 6 — H2.4 (`Aliquot-v6-Dual-Cat1`) & H2.1 (`kappa`) Audit")
    print("=" * 88)

    # 1. Exact Worst-Case Adversarial DFR = 0 Audit on all 3 Cat-1 LWR Profiles
    print("\n[1] Adversarial Worst-Case LWR-v6-Cat1 Z_{4q} Zero-DFR Audit:")
    lwr_dfr_results: dict[str, Any] = {}
    for lp in (ALIQUOT_LWR_V6_CAT1_TOY, ALIQUOT_LWR_V6_CAT1_LOWPK_128, ALIQUOT_LWR_V6_CAT1_BAL_128):
        wc = verify_adversarial_worst_case_dfr0_lwr(lp)
        lwr_dfr_results[lp.name] = {
            **wc,
            "pk_bytes": lp.pk_bytes,
            "ct_bytes": lp.ct_bytes,
            "u_bytes": lp.u_bytes,
            "v_bytes": lp.v_bytes,
            "nbar_a": lp.nbar_a,
            "nbar_b": lp.nbar_b,
            "payload_bits": 128,
            "tail_zero_nibbles": lp.nbar_a * lp.nbar_b - 32,
        }
        print(
            f"  PASS {lp.name:30s} | ({lp.nbar_a}x{lp.nbar_b}) | PK={lp.pk_bytes:5d} B CT={lp.ct_bytes:5d} B | "
            f"err_4q={wc['worst_case_delta_4q']}/{wc['threshold_4q']} (margin={wc['exact_margin_4q']})"
        )

    # 2. Cross-Profile Suite-ID Domain Isolation Audit (fixes Astra-Max Child 2 LOW finding!)
    print("\n[2] Cross-Profile Suite-ID Seed Isolation Audit:")
    kem_low = AliquotV6DualCat1KEM(ALIQUOT_V6_DUAL_CAT1_LOWPK)
    kem_bal = AliquotV6DualCat1KEM(ALIQUOT_V6_DUAL_CAT1_BALANCED)
    shared_root = b"p6-shared-root-seed-isolation-test"
    pk_l, sk_l = kem_low.keygen(shared_root)
    pk_b, sk_b = kem_bal.keygen(shared_root)
    z_rej_l, z_rej_b = sk_l[64:96], sk_b[64:96]
    pk_rank_l = pk_l[ALIQUOT_V6_DUAL_CAT1_LOWPK.lwr.pk_bytes :]
    pk_rank_b = pk_b[ALIQUOT_V6_DUAL_CAT1_BALANCED.lwr.pk_bytes :]
    assert z_rej_l != z_rej_b, "Suite-ID isolation failed: z_rej collided!"
    assert pk_rank_l != pk_rank_b, "Suite-ID isolation failed: Rank PK collided!"
    print("  PASS LowPK vs Balanced under identical root seed: z_rej distinct & Rank PK distinct!")

    # 3. End-to-End Round-Trip, Bit-Sliced Parity, Active CCA2 Tampers & Deterministic Parity Vectors
    print("\n[3] End-to-End Dual-Cat1 Round-Trip, Bit-Sliced Parity, CCA2 Tamper & Parity Vectors:")
    print(f"  {'Profile':28s} | {'PK (B)':>7s} | {'CT (B)':>7s} | {'PK+CT':>7s} | {'vs P5 Bal':>9s} | {'RT':>5s} | {'Tamper':>6s} | {'BS Parity'}")
    print("  " + "-" * 96)

    p5_bal_sum = 49872
    p4_dual_sum = 65021
    profiles_summary: dict[str, Any] = {}
    parity_vectors: dict[str, Any] = {}

    for dp in (ALIQUOT_V6_DUAL_CAT1_TOY, ALIQUOT_V6_DUAL_CAT1_LOWPK, ALIQUOT_V6_DUAL_CAT1_BALANCED):
        is_toy = "Toy" in dp.name
        n_trials = 8 if is_toy else 2
        kem = AliquotV6DualCat1KEM(dp, use_bitsliced_decoder=is_toy)
        kem_bs = AliquotV6DualCat1KEM(dp, use_bitsliced_decoder=True)

        # Deterministic parity vector (trial 0) + randomized extra round-trips
        kg_seed_ascii = f"p6-parity-h24-kg|{dp.name}"
        enc_seed_ascii = f"p6-parity-h24-enc|{dp.name}"

        t_kg, t_enc, t_dec = [], [], []
        ok_cnt = 0
        for tr in range(n_trials):
            s_kg = kg_seed_ascii.encode("ascii") if tr == 0 else f"p6-rt-kg-{dp.name}-{tr}".encode()
            s_enc = enc_seed_ascii.encode("ascii") if tr == 0 else f"p6-rt-enc-{dp.name}-{tr}".encode()

            t0 = time.perf_counter()
            pk, sk = kem.keygen(s_kg)
            t_kg.append((time.perf_counter() - t0) * 1000.0)
            assert len(pk) == dp.pk_bytes and len(sk) == dp.sk_bytes

            t0 = time.perf_counter()
            det = kem.encaps_detailed(pk, s_enc)
            t_enc.append((time.perf_counter() - t0) * 1000.0)
            ct, ss_enc = det["ct"], det["ss"]
            assert len(ct) == dp.ct_bytes

            t0 = time.perf_counter()
            ss_dec = kem.decaps(sk, ct)
            t_dec.append((time.perf_counter() - t0) * 1000.0)
            assert ss_dec == ss_enc
            ok_cnt += 1

            if tr == 0:
                # Bit-sliced decoder parity check on canonical vector!
                ss_bs = kem_bs.decaps(sk, ct)
                assert ss_bs == ss_enc, f"Bit-sliced parity mismatch on {dp.name}!"

                # Active CCA2 cross-leg & tail & truncation tamper suite
                tamper_ok = 0
                tamper_tot = 0

                # (a) Flip 1 bit in LWR leg U (byte 0)
                bad_lwr0 = bytearray(ct)
                bad_lwr0[0] ^= 0x01
                rej_lwr0 = kem.decaps(sk, bytes(bad_lwr0))
                tamper_tot += 1
                if rej_lwr0 != ss_enc:
                    tamper_ok += 1

                # (b) Flip 1 bit in LWR leg V tail (last byte of CT_1 — covers tail nibbles on 6x6!)
                bad_vtail = bytearray(ct)
                bad_vtail[dp.lwr.ct_bytes - 1] ^= 0x01
                rej_vtail = kem.decaps(sk, bytes(bad_vtail))
                tamper_tot += 1
                if rej_vtail != ss_enc:
                    tamper_ok += 1

                # (c) Flip 1 bit in Rank leg CT (last byte of CT_2)
                bad_rank_last = bytearray(ct)
                bad_rank_last[-1] ^= 0x01
                rej_rank_last = kem.decaps(sk, bytes(bad_rank_last))
                tamper_tot += 1
                if rej_rank_last != ss_enc:
                    tamper_ok += 1

                # (d) Truncated CT
                rej_trunc = kem.decaps(sk, ct[:-1])
                tamper_tot += 1
                if rej_trunc != ss_enc:
                    tamper_ok += 1

                # (e) Flip bit in Rank PK spare bit if any exists (Toy has 14*5*31=2170 -> 6 spare bits)
                if (dp.rank.k * dp.rank.l_a * dp.rank.m) & 7:
                    bad_pk = bytearray(pk)
                    bad_pk[-1] |= 0x80
                    tamper_tot += 1
                    try:
                        kem.encaps(bytes(bad_pk), b"spare-test")
                    except ValueError:
                        tamper_ok += 1

                assert tamper_ok == tamper_tot

                pk1 = pk[: dp.lwr.pk_bytes]
                pk2 = pk[dp.lwr.pk_bytes :]
                ct1 = det["ct1"]
                ct2 = det["ct2"]
                parity_vectors[dp.name] = {
                    "suite_id_ascii": dp.name,
                    "lwr_leg_name": dp.lwr.name,
                    "rank_leg_name": dp.rank.name,
                    "kg_seed_ascii": kg_seed_ascii,
                    "enc_seed_ascii": enc_seed_ascii,
                    "pk_bytes": dp.pk_bytes,
                    "sk_bytes": dp.sk_bytes,
                    "ct_bytes": dp.ct_bytes,
                    "pk_plus_ct_bytes": dp.pk_plus_ct_bytes,
                    "lwr_pk_bytes": dp.lwr.pk_bytes,
                    "lwr_ct_bytes": dp.lwr.ct_bytes,
                    "rank_pk_bytes": dp.rank.pk_bytes,
                    "rank_ct_bytes": dp.rank.ct_bytes,
                    "h_pk_hex": det["h_pk"].hex(),
                    "m1_hex": det["m1"].hex(),
                    "m2_hex": det["m2"].hex(),
                    "theta1_hex": det["theta1"].hex(),
                    "theta2_hex": det["theta2"].hex(),
                    "h_ct_hex": det["h_ct"].hex(),
                    "pk_lwr_shake256_32": _shake256_hex(pk1),
                    "pk_rank_shake256_32": _shake256_hex(pk2),
                    "pk_shake256_32": _shake256_hex(pk),
                    "sk_shake256_32": _shake256_hex(sk),
                    "ct_lwr_shake256_32": _shake256_hex(ct1),
                    "ct_rank_shake256_32": _shake256_hex(ct2),
                    "ct_shake256_32": _shake256_hex(ct),
                    "ss_hex": ss_enc.hex(),
                    "rej_ss_lwr_flip0_hex": rej_lwr0.hex(),
                    "rej_ss_lwr_vtail_flip_hex": rej_vtail.hex(),
                    "rej_ss_rank_flip_last_hex": rej_rank_last.hex(),
                    "rej_ss_trunc_hex": rej_trunc.hex(),
                    "bitsliced_decoder_bit_exact": True,
                }

        delta_p5 = f"{(dp.pk_plus_ct_bytes / p5_bal_sum - 1.0) * 100.0:+6.2f}%" if not is_toy else "   Toy   "
        bad_ev = rank_sampler_bad_event_stats(
            dp.rank.m, dp.rank.d_a, dp.rank.d_b, dp.rank.d_2, dp.rank.n_gab, dp.rank.independent_f2
        )
        profiles_summary[dp.name] = {
            "pk_bytes": dp.pk_bytes,
            "sk_bytes": dp.sk_bytes,
            "ct_bytes": dp.ct_bytes,
            "pk_plus_ct_bytes": dp.pk_plus_ct_bytes,
            "delta_vs_p5_balanced_pct": round((dp.pk_plus_ct_bytes / p5_bal_sum - 1.0) * 100.0, 2) if not is_toy else None,
            "delta_vs_p4_dual_pct": round((dp.pk_plus_ct_bytes / p4_dual_sum - 1.0) * 100.0, 2) if not is_toy else None,
            "lwr_shape": f"{dp.lwr.nbar_a}x{dp.lwr.nbar_b}",
            "rank_params": f"m={dp.rank.m},n={dp.rank.n},k={dp.rank.k},d=({dp.rank.d_a},{dp.rank.d_b},{dp.rank.d_2}),L=({dp.rank.l_a},{dp.rank.l_b})",
            "exact_dfr0_lwr": True,
            "exact_dfr0_rank": dp.rank.zero_dfr_guaranteed,
            "rank_sampler_bad_events_log2": bad_ev,
            "round_trips_passed": f"{ok_cnt}/{n_trials}",
            "cca2_tampers_passed": f"{tamper_ok}/{tamper_tot}",
            "bitsliced_parity": True,
            "python_mean_ms": {
                "keygen": round(float(np.mean(t_kg)), 2),
                "encaps": round(float(np.mean(t_enc)), 2),
                "decaps": round(float(np.mean(t_dec)), 2),
            },
        }
        print(
            f"  {dp.name:28s} | {dp.pk_bytes:7d} | {dp.ct_bytes:7d} | {dp.pk_plus_ct_bytes:7d} | "
            f"{delta_p5:>9s} | {ok_cnt:2d}/{n_trials:<2d} | {tamper_ok:2d}/{tamper_tot:<3d} | BIT-EXACT"
        )

    # Assert exact H2.4 target wire sizes (Opus 5.5 Lemma 10.2 falsifier!)
    assert ALIQUOT_V6_DUAL_CAT1_LOWPK.pk_bytes == 14977
    assert ALIQUOT_V6_DUAL_CAT1_LOWPK.ct_bytes == 28255
    assert ALIQUOT_V6_DUAL_CAT1_LOWPK.pk_plus_ct_bytes == 43232
    assert ALIQUOT_V6_DUAL_CAT1_BALANCED.pk_bytes == 18281
    assert ALIQUOT_V6_DUAL_CAT1_BALANCED.ct_bytes == 24955
    assert ALIQUOT_V6_DUAL_CAT1_BALANCED.pk_plus_ct_bytes == 43236
    assert ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.pk_plus_ct_bytes == 52358
    assert ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.pk_plus_ct_bytes == 52362

    # 4. Run H2.1 Heuristic Operator-Norm `kappa` Probe (20 real LWR-v5-Bal keys, 64 restarts)
    print("\n[4] H2.1 Heuristic Operator-Norm `kappa` Probe (20 real LWR-v5-Bal keys, 64 restarts):")
    h21 = run_h2_1_kappa_probe(n_keys=20, n_restarts=64, max_iters=30)
    print(f"  kappa_B feasible lo (E_B)   : median={h21['kappa_B_feasible_lo']['median']:.5f} (range {h21['kappa_B_feasible_lo']['min']:.5f}..{h21['kappa_B_feasible_lo']['max']:.5f})")
    print(f"  kappa_S feasible lo (S)     : median={h21['kappa_S_feasible_lo']['median']:.5f} (range {h21['kappa_S_feasible_lo']['min']:.5f}..{h21['kappa_S_feasible_lo']['max']:.5f})")
    print(f"  kappa_S SVD upper bound     : median={h21['kappa_S_svd_upper_bound']['median']:.5f} (range {h21['kappa_S_svd_upper_bound']['min']:.5f}..{h21['kappa_S_svd_upper_bound']['max']:.5f})")
    print(f"  Separate-side midpoint (h.) : median={h21['separate_side_triangle_midpoint_heuristic']['median']:.5f}, with e_V={h21['separate_side_with_eV_heuristic']['median']:.5f}")
    print(f"  Certified gain (bits/coord) : {h21['certified_bits_per_coord_gain']:.4f} (formal Shor-SDP solved={h21['formal_shor_sdp_solved']})")
    print(f"  H2.1 Verdict                : {h21['verdict']} ({h21['elapsed_seconds']:.2f}s)")

    ledger: dict[str, Any] = {
        "schema_version": "6.0.0",
        "suite": "InkPool / Aliquot Phase 6 — H2.4 Aliquot-v6-Dual-Cat1 & H2.1 Kappa Probe",
        "security_model_boundary": {
            "aliquot_v6_dual_cat1": {
                "target_level": "NIST Category 1 (AES-128 Grover gate equivalence, matching FrodoKEM-640 128-bit payload)",
                "per_leg_payload_bits": 128,
                "combined_payload_bits": 256,
                "single_oracle_residual": "128-bit FO preimage search (~2^64 Grover iterations of SHAKE256 + full PKE re-encryption, exceeding AES-128 gate depth)",
                "suite_id_domain_separated": True,
                "qrom_ind_cca2_status": "Conditional (exact DFR=0 eliminates failure term delta=0; concrete QROM split-PRF combiner bound pending)",
            },
            "aliquot_v5_dual_balanced_q128": {
                "target_level": "Literal Q128 query-count QROM (256-bit per-leg payload -> 2^128 Grover even after one oracle breaks a leg)",
                "pk_bytes": 21585,
                "ct_bytes": 28287,
                "pk_plus_ct_bytes": 49872,
            },
        },
        "lwr_v6_cat1_dfr0_audit": lwr_dfr_results,
        "suite_id_isolation_verified": True,
        "profiles": profiles_summary,
        "parity_vectors": parity_vectors,
        "h2_1_kappa_probe": h21,
        "total_wall_seconds": round(time.perf_counter() - t_start, 2),
    }

    if write_json:
        out_path = WORKSPACE_ROOT / "results" / "phase6_h2_4_dual_cat1.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
        print(f"\n[WROTE] {out_path} ({out_path.stat().st_size:,} bytes)")

    print(f"\n[ALL H2.4 & H2.1 CHECKS PASSED] Total wall time: {ledger['total_wall_seconds']:.2f}s")
    return ledger


def main() -> None:
    parser = argparse.ArgumentParser(description="Phase 6 H2.4 Dual-Cat1 & H2.1 Kappa Probe")
    parser.add_argument("--no-write", action="store_true", help="Do not overwrite results/phase6_h2_4_dual_cat1.json")
    args = parser.parse_args()
    run_full_phase6_h2_audit(write_json=not args.no_write)


if __name__ == "__main__":
    main()

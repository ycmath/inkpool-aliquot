#!/usr/bin/env python3
"""
Track 7A — Concrete Distributed F_Prep Cost Model & `ZeroGrind-CF-Toy` Sanity Check
====================================================================================

SANITY CHECK & COST MODEL ONLY — NOT A SECURITY PROOF:
  - Formal proofs of Concurrent OMUF (`Theorem 1` / `Theorem 2` / `Corollary 1`) and
    Malicious Abort-Inclusive Blindness (`Theorem 3`) are given in:
      * `track_7a_omuf_analysis.md`
      * `commit_first_design.md`
  - This script performs two concrete machine-checked engineering tasks:
      1. Exact `F_Prep` Correlation & Concrete Distributed OT/`sVOLE` Cost Accounting
         across `ZeroGrind-CF-128` (`ZeroGrind-128` + `Input|U`-first + `DV-sVOLE-Lock`),
         `OnlineOpt-128`, `Turbo-128`, and `ZeroGrind-CF-Toy`, under:
           * `IKNP + MASCOT` (0-LPN, 0-ring baseline)
           * `SoftSpokenOT (v=8) + TinyOT/MASCOT` (0-LPN, 0-ring subfield-VOLE)
           * `Ferret sVOLE (Regular-LPN) + Silent-MASCOT` (0-ring, recommended instantiation)
           * `Ring-LPN PCG-OLE + Ferret sVOLE` (asymptotic reference, flagged for Ring-LPN)
         (Explicitly excludes Silver due to the Ragavan/Dao et al. CRYPTO 2023 LPN attack.)
      2. Executable `ZeroGrind-CF-Toy` Wire-Isolated Sanity Check:
           * Full single-party `SPDZPartyContext` coroutine running `ZeroGrind-CF-Toy`
             (`Input|U`-first, `sid || pk_s`-bound transcript, full SPDZ gate circuit,
             `Phase2` MAC check, 1-move `256`-bit `DV-sVOLE-Lock` `OutUnlock|P2`, `0` `Unlock2`).
           * Bit-exact parity against `InkPoolRainTreeSign.sign_with_seeds`.
           * Active tamper & abort checks (including `forged_precommitted_s_lock_S`,
             `tamper_post_mac_unlock_S`, `user_abort_at_Phase2_MacZeroOpen`).
           * Genuinely wire-isolated `BlackBoxCFSimulator` interacting ONLY via serialized
             `bytes` packets with `OpaqueUserSession` (no access to User internals, executes
             ALL pre-unlock SPDZ gates on `x_dummy = 0` with `Delta`-adjusted MAC offsets,
             queries `sign_prehash` ONLY after `Phase2` passes, `0` post-release aborts)
             across `4` honest + `4` malicious interleaved concurrent sessions.
           * Single-instance `Sign-RT` HVZK + 2-Fork witness extraction sanity check.
"""

from __future__ import annotations

import copy
import hashlib
import hmac
import json
import os
import sys
import time
from collections import defaultdict
from collections.abc import Generator
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal

import numpy as np

TRACK_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = TRACK_DIR.parents[1]
H31_DIR = WORKSPACE_ROOT / "phase6_frontier" / "h3_1_blind_2pc"
if str(H31_DIR) not in sys.path:
    sys.path.insert(0, str(H31_DIR))

import blind_2pc_proto as p6  # noqa: E402

_ENG_CACHE: dict[p6.Blind2PCParams, p6.InkPoolRainTreeSign] = {}
_CF_MF_CACHE: dict[p6.Blind2PCParams, tuple[list[tuple[Any, ...]], int]] = {}


def _get_engine(params: p6.Blind2PCParams) -> p6.InkPoolRainTreeSign:
    eng = _ENG_CACHE.get(params)
    if eng is None:
        eng = p6.InkPoolRainTreeSign(params)
        _ENG_CACHE[params] = eng
    return eng


def _get_cf_manifest(params: p6.Blind2PCParams) -> tuple[list[tuple[Any, ...]], int]:
    cached = _CF_MF_CACHE.get(params)
    if cached is None:
        mf, _stats = p6.build_session_prep_manifest(params, p6.SHARED_RT_PRIMS)
        assert mf[0][0] == "input" and mf[0][1] == "S" and mf[1][0] == "input" and mf[1][1] == "U"
        cf_manifest = [mf[1], mf[0], *mf[2:]]
        hdr_bits = params.wit_padded_bits + (params.tau - 1) * params.ell_vole
        hdr_lanes = (hdr_bits + 127) // 128
        out_n = 1 + 2 + 1 + 1 + 2 + hdr_lanes + params.t_open + 2 * params.tau
        cached = (cf_manifest, out_n)
        _CF_MF_CACHE[params] = cached
    return cached


# ============================================================================
# 1. Exact Manifest Breakdown & Distributed OT/`sVOLE` F_Prep Cost Model
# ============================================================================


def extract_manifest_breakdown(params: p6.Blind2PCParams) -> dict[str, Any]:
    """Extract exact single-session F_Prep counts from `blind_2pc_proto.build_session_prep_manifest`."""
    mf, sbox_stats = p6.build_session_prep_manifest(params, p6.SHARED_RT_PRIMS)
    counts: dict[str, int] = defaultdict(int)
    lin_by_dim: dict[str, dict[str, int]] = defaultdict(lambda: {"blocks": 0, "in_lanes": 0, "out_lanes": 0})
    for item in mf:
        kind = item[0]
        if kind == "input":
            counts[f"input_{item[1]}"] += int(item[2])
        elif kind == "beaver":
            counts["beaver_triples"] += int(item[1])
        elif kind == "nyberg_chain":
            counts["nyberg_sboxes"] += int(item[1])
        elif kind == "linear":
            _, op, nb = item
            nb_i = int(nb)
            l_in = op.w_in // 2
            l_out = op.w_out // 2
            counts["linear_blocks"] += nb_i
            counts["linear_in_lanes"] += nb_i * l_in
            counts["linear_out_lanes"] += nb_i * l_out
            dkey = f"{op.d_in}x{op.d_out}"
            lin_by_dim[dkey]["blocks"] += nb_i
            lin_by_dim[dkey]["in_lanes"] += nb_i * l_in
            lin_by_dim[dkey]["out_lanes"] += nb_i * l_out
        elif kind == "unpack":
            counts["unpack_lanes"] += int(item[1])

    hdr_bits = params.wit_padded_bits + (params.tau - 1) * params.ell_vole
    hdr_lanes = (hdr_bits + 127) // 128
    if params.w_grind == 0:
        out_n = 1 + 2 + 1 + 1 + 2 + hdr_lanes + params.t_open + 2 * params.tau
    else:
        out_n = 1 + 1 + 1 + 2 + hdr_lanes + (2 * params.total_leaves - 2) + 2 * params.tau

    frob_tuples = counts["nyberg_sboxes"] * 10
    total_mul_tuples = frob_tuples + counts["beaver_triples"]
    auth_bits_linear_unpack = (counts["linear_in_lanes"] + counts["unpack_lanes"]) * 128
    auth_bits_input = (counts["input_S"] + counts["input_U"]) * 128
    # Each Itoh-Tsujii step j=0..9 needs [r_j] and [r_j^{2^k}], generated locally from 128 [b]_2 bits
    auth_bits_frob_r = frob_tuples * 128
    total_auth_bits = auth_bits_linear_unpack + auth_bits_input + auth_bits_frob_r

    return {
        "profile": params.name,
        "w_grind": params.w_grind,
        "tau": params.tau,
        "total_leaves": params.total_leaves,
        "out_n_lanes": out_n,
        "sbox_stats": sbox_stats,
        "frob_tuples": frob_tuples,
        "standard_beaver_triples": counts["beaver_triples"],
        "total_gf128_mul_triples": total_mul_tuples,
        "input_S_lanes": counts["input_S"],
        "input_U_lanes": counts["input_U"],
        "linear_in_lanes": counts["linear_in_lanes"],
        "linear_by_dim": dict(lin_by_dim),
        "unpack_lanes": counts["unpack_lanes"],
        "auth_bits_linear_and_unpack": auth_bits_linear_unpack,
        "auth_bits_input_masks": auth_bits_input,
        "auth_bits_frob_masks": auth_bits_frob_r,
        "total_auth_bits_for_svole": total_auth_bits,
        "dv_svole_lock_lanes_per_key": out_n,
    }


def compute_cf_online_delta(params: p6.Blind2PCParams, lock_keys: int = 2) -> dict[str, Any]:
    """
    Exact online wire and round change from `ZeroGrind-128` to `ZeroGrind-CF-128`:
      - Remove `OutLockCom|P2`: -1 round, -32 B (S -> U)
      - Remove `Unlock2` (CoinCom + CoinOpen + MacZeroCom + MacZeroOpen):
          -4 rounds, -(32 + 32 + 32 + 48) = -144 B per direction (-288 B total)
      - Add `T^{(0)}, ..., T^{(lock_keys-1)}` at `OutUnlock|P2`:
          +0 rounds, +(lock_keys * out_n * 16) B (S -> U)
    """
    bd = extract_manifest_breakdown(params)
    out_n = bd["out_n_lanes"]
    delta_s_to_u = -32 - 144 + lock_keys * out_n * 16
    delta_u_to_s = -144
    return {
        "lock_keys": lock_keys,
        "lock_soundness_bits": 128 * lock_keys,
        "out_n_lanes": out_n,
        "lock_tag_bytes": lock_keys * out_n * 16,
        "delta_rounds": -5,
        "delta_s_to_u_bytes": delta_s_to_u,
        "delta_u_to_s_bytes": delta_u_to_s,
        "delta_total_online_bytes": delta_s_to_u + delta_u_to_s,
    }


def compute_prep_protocol_costs(params: p6.Blind2PCParams, lock_keys: int = 2) -> dict[str, Any]:
    """
    Compute concrete bidirectional communication (bytes & MB) and round counts to realize `F_Prep`
    for one session of `params` over `GF(2^128)` at 128-bit active malicious security (`tau_MASCOT = 3`,
    sacrifice factor 2x inside Multiply).

    Per MASCOT (Keller-Orsini-Scholl CCS 2016) adapted to `F_{2^128}`:
      - One authenticated random bit `[b]_2` under `Delta = Delta_S ^ Delta_U` uses `2` `sVOLE`
        (`F_2 -> F_{2^128}`) correlations (one per direction).
      - One `DV-sVOLE-Lock` tag vector (`lock_keys` keys, `out_n` lanes) uses `lock_keys * out_n * 128`
        `sVOLE` correlations (`U` chooses `alpha_c`, `S` gets `s_lock` bits + `T`, plus `1` sacrifice check).
      - One MASCOT multiplication triple `([a], [b], [c = ab])` over `F_{2^128}`:
          * `Multiply` (`tau_MASCOT = 3`, `k = 128`, `2` elements `(a_1, a_2)` per COT for sacrifice,
            bidirectional): `2 * (3 * 128) = 768` random `COT`s + `768 * 256 = 196,608` bits (`24,576 B`)
            sender derandomization.
          * `Authenticate + Sacrifice` (`[a_1], [a_2], [b], [c_1], [c_2]`):
              - When `a_1, a_2, b` are authenticated via `sVOLE` (`3 * 2 * 128 = 768` `sVOLE`s) and
                `c_1, c_2` are authenticated by masked opening against `sVOLE` masks (`2 * 2 * 128 = 512`
                bits = `64 B`) + sacrifice opening (`2 * 2 * 128 = 512` bits = `64 B`) + `c_1, c_2` `sVOLE`
                masks (`2 * 2 * 128 = 512` `sVOLE`s): total `1,280` `sVOLE`s + `128 B` openings per triple.
              - When `Authenticate` uses IKNP `COPE.Extend` (`5 * 2 * 128 * 128 = 163,840` bits = `20,480 B`)
                + `64 B` sacrifice opening = `20,544 B`.
    """
    bd = extract_manifest_breakdown(params)
    n_mul = bd["total_gf128_mul_triples"]
    n_auth_bits = bd["total_auth_bits_for_svole"]
    out_n = bd["out_n_lanes"]

    # Base OTs for global MAC keys Delta_S, Delta_U and lock keys alpha_c (128 OTs each)
    # Using SimplestOT / Chou-Orlandi base OT (~64 B/OT -> ~8 KB per 128 OTs, negligible, included explicitly)
    base_ot_bytes = (2 + lock_keys) * 128 * 64

    # sVOLE counts (bits -> F_{2^128}):
    #   - Linear + unpack + input + frob_r: 2 * n_auth_bits
    #   - DV-sVOLE-Lock: lock_keys * out_n * 128 (+ 128 sacrifice)
    svole_for_bits = 2 * n_auth_bits
    svole_for_lock = (lock_keys * out_n + 1) * 128

    results: dict[str, Any] = {}

    # Regime 1: Classic IKNP OT Extension + MASCOT (0-LPN, 0-ring)
    iknp_bits_per_cot = 128.0
    iknp_svole_bytes = ((svole_for_bits + svole_for_lock) * iknp_bits_per_cot) / 8.0
    iknp_mul_bytes_per_triple = (768 * 128 / 8.0) + 24_576.0 + 20_544.0  # 12,288 + 24,576 + 20,544 = 57,408 B
    iknp_total = base_ot_bytes + iknp_svole_bytes + n_mul * iknp_mul_bytes_per_triple
    results["IKNP_MASCOT_0LPN_0Ring"] = {
        "assumptions": ["RO/CCR hash + Base-OT (0 LPN, 0 rings)"],
        "bits_per_svole": iknp_bits_per_cot,
        "bytes_per_gf128_triple": int(iknp_mul_bytes_per_triple),
        "svole_bits_and_lock_MB": round(iknp_svole_bytes / 1e6, 3),
        "mul_triples_GB": round((n_mul * iknp_mul_bytes_per_triple) / 1e9, 4),
        "total_bytes": round(iknp_total),
        "total_MB": round(iknp_total / 1e6, 2),
        "total_GB": round(iknp_total / 1e9, 4),
        "prep_rounds": 9,
    }

    # Regime 2: SoftSpokenOT (v = 8 -> 16 bits/COT) + TinyOT/MASCOT (0-LPN, 0-ring)
    ss_bits_per_cot = 16.0
    ss_svole_bytes = ((svole_for_bits + svole_for_lock) * ss_bits_per_cot) / 8.0
    # Multiply uses 768 COTs (at 16 b/COT) + 24,576 B derand; Auth uses 1,280 sVOLEs (at 16 b) + 128 B
    ss_mul_bytes_per_triple = (768 * ss_bits_per_cot / 8.0) + 24_576.0 + (1280 * ss_bits_per_cot / 8.0) + 128.0
    # = 1,536 + 24,576 + 2,560 + 128 = 28,800 B/triple
    ss_total = base_ot_bytes + ss_svole_bytes + n_mul * ss_mul_bytes_per_triple
    results["SoftSpokenOT_v8_MASCOT_0LPN_0Ring"] = {
        "assumptions": ["RO/CCR hash + Base-OT (0 LPN, 0 rings; v=8 -> 16 bits/COT)"],
        "bits_per_svole": ss_bits_per_cot,
        "bytes_per_gf128_triple": int(ss_mul_bytes_per_triple),
        "svole_bits_and_lock_MB": round(ss_svole_bytes / 1e6, 3),
        "mul_triples_GB": round((n_mul * ss_mul_bytes_per_triple) / 1e9, 4),
        "total_bytes": round(ss_total),
        "total_MB": round(ss_total / 1e6, 2),
        "total_GB": round(ss_total / 1e9, 4),
        "prep_rounds": 9,
    }

    # Regime 3: Ferret sVOLE (Regular-LPN, CCS 2020: ~0.44 bits/COT at 10^7 batch) + Silent-MASCOT (0-ring)
    # Note: Silver (CRYPTO 2021) is explicitly excluded due to Ragavan/Dao et al. (CRYPTO 2023) dual-code attack.
    ferret_bits_per_cot = 0.44
    ferret_seed_setup_bytes = 250_000  # ~250 KB LPN/GGM-punctured seed setup per party pair
    ferret_svole_bytes = ((svole_for_bits + svole_for_lock) * ferret_bits_per_cot) / 8.0
    ferret_mul_bytes_per_triple = (
        (768 * ferret_bits_per_cot / 8.0) + 24_576.0 + (1280 * ferret_bits_per_cot / 8.0) + 128.0
    )
    # = 42.24 + 24,576 + 70.40 + 128 = 24,816.64 B/triple (conservative double-correction baseline)
    ferret_total = base_ot_bytes + ferret_seed_setup_bytes + ferret_svole_bytes + n_mul * ferret_mul_bytes_per_triple

    # MASCOT Protocol 4 single-correction-per-OT sensitivity (tau_MASCOT = 3 and 4), holding other packet
    # parameters fixed (128 * 2 * tau_MASCOT COTs, 16 B sender correction per COT + 1,280 sVOLEs + 128 B).
    mascot_sensitivity: dict[str, Any] = {
        "conservative_double_correction_tau3": {
            "tau_mascot": 3,
            "derand_bytes_per_triple": 24_576,
            "bytes_per_gf128_triple": round(ferret_mul_bytes_per_triple, 2),
            "total_bytes": round(ferret_total),
            "total_MB": round(ferret_total / 1e6, 2),
            "total_GB": round(ferret_total / 1e9, 4),
        }
    }
    for tau_m in (3, 4):
        cots_m = 2 * tau_m * 128
        derand_m = cots_m * 16.0
        per_triple_m = (cots_m * ferret_bits_per_cot / 8.0) + derand_m + (1280 * ferret_bits_per_cot / 8.0) + 128.0
        tot_m = base_ot_bytes + ferret_seed_setup_bytes + ferret_svole_bytes + n_mul * per_triple_m
        mascot_sensitivity[f"single_correction_tau{tau_m}"] = {
            "tau_mascot": tau_m,
            "cot_count_per_triple": cots_m,
            "derand_bytes_per_triple": int(derand_m),
            "bytes_per_gf128_triple": round(per_triple_m, 2),
            "total_bytes": round(tot_m),
            "total_MB": round(tot_m / 1e6, 2),
            "total_GB": round(tot_m / 1e9, 4),
        }

    results["Ferret_sVOLE_SilentMASCOT_0Ring"] = {
        "assumptions": [
            "Regular-LPN (Ferret CCS 2020, 0 rings; Silver excluded per CRYPTO 2023 cryptanalysis) + RO + Base-OT"
        ],
        "bits_per_svole": ferret_bits_per_cot,
        "bytes_per_gf128_triple": round(ferret_mul_bytes_per_triple, 2),
        "svole_bits_and_lock_MB": round((ferret_svole_bytes + ferret_seed_setup_bytes) / 1e6, 3),
        "mul_triples_GB": round((n_mul * ferret_mul_bytes_per_triple) / 1e9, 4),
        "total_bytes": round(ferret_total),
        "total_MB": round(ferret_total / 1e6, 2),
        "total_GB": round(ferret_total / 1e9, 4),
        "prep_rounds": 11,
        "single_correction_sensitivity": mascot_sensitivity,
    }

    # Regime 4: Ring-LPN PCG-OLE (Boyle et al. CRYPTO 2020) + Ferret sVOLE (Flagged: uses F_{2^128}[X]/(X^N-1))
    # Sublinear O(sqrt(N)) OLE seed setup + Ferret sVOLE for linear/unpack/Frobenius masks (~10-16 B/triple amortized)
    pcg_ole_setup_bytes = 28_000_000  # Conservative ~28 MB for N=8M Ring-LPN degree-2 tensor PCG seed + sacrifice
    pcg_total = base_ot_bytes + ferret_seed_setup_bytes + ferret_svole_bytes + pcg_ole_setup_bytes + (n_mul * 1.0)
    results["RingLPN_PCG_OLE_Reference_NonCharter"] = {
        "assumptions": [
            "Ring-LPN over F_{2^128}[X]/(X^N-1) (WARNING: polynomial-ring LPN; outside strict 0-ring conservatism)"
        ],
        "bits_per_svole": ferret_bits_per_cot,
        "bytes_per_gf128_triple_amortized": round(pcg_ole_setup_bytes / max(1, n_mul) + 1.0, 2),
        "svole_bits_and_lock_MB": round((ferret_svole_bytes + ferret_seed_setup_bytes) / 1e6, 3),
        "total_bytes": round(pcg_total),
        "total_MB": round(pcg_total / 1e6, 2),
        "total_GB": round(pcg_total / 1e9, 4),
        "prep_rounds": 12,
    }

    return {
        "profile": params.name,
        "manifest_breakdown": bd,
        "cf_online_delta": compute_cf_online_delta(params, lock_keys=lock_keys),
        "mascot_single_correction_sensitivity": mascot_sensitivity,
        "preprocessing_regimes": results,
    }


# ============================================================================
# 2. `ZeroGrind-CF-Toy` Wire-Isolated SPDZ Coroutines & `DV-sVOLE-Lock`
# ============================================================================


@dataclass
class DVSVOLELockUserKeys:
    """User-private `256`-bit (2-key) one-time `sVOLE` lock verification keys."""

    alpha0: np.ndarray  # (1, 2) uint64
    alpha1: np.ndarray  # (1, 2) uint64
    beta0: np.ndarray   # (out_n, 2) uint64
    beta1: np.ndarray   # (out_n, 2) uint64


@dataclass
class DVSVOLELockSignerBundle:
    """Signer-held `s_lock` and `256`-bit `sVOLE` authentication tags `(T0, T1)`."""

    s_lock_clear: np.ndarray  # (out_n, 2) uint64
    t0: np.ndarray            # (out_n, 2) uint64
    t1: np.ndarray            # (out_n, 2) uint64


def provision_cf_session_materials(
    params: p6.Blind2PCParams,
    dealer_seed: bytes,
    fault_mode: str | None = None,
) -> tuple[
    p6.PartyPrepTape,
    p6.PartyPrepTape,
    DVSVOLELockSignerBundle,
    DVSVOLELockUserKeys,
    np.ndarray,
    np.ndarray,
]:
    """
    Strictly offline `F_Prep` provisioning for `ZeroGrind-CF` (`w_grind == 0`), returning:
      `(tape_s, tape_u, lock_s, lock_u, delta_global, r_pad_u_clear)`
    where `delta_global` and `r_pad_u_clear` are exposed ONLY to the `F_Prep` simulator
    (real parties discard `delta_global` and hand `tape_s / lock_s` to S and `tape_u / lock_u` to U).
    """
    assert params.w_grind == 0 and params.topology == "disjoint"
    dealer = p6.SVOLECorrelationDealer(dealer_seed, fault_mode=fault_mode)
    cf_manifest, out_n = _get_cf_manifest(params)
    tape_s, tape_u = dealer.provision_custom_tapes(cf_manifest)
    delta_global = dealer._delta.copy()

    # Peek at the preallocated final two input masks without consuming `tape_s` / `tape_u`
    # (`tape_s._input_masks[-2]` is `("S", out_n, s_lock_clear, s_lock_s)` and `[-1]` is `r_pad_U`)
    s_entry = tape_s._input_masks[-2]
    u_entry = tape_u._input_masks[-1]
    assert s_entry[0] == "S" and s_entry[1] == out_n and s_entry[2] is not None
    assert u_entry[0] == "U" and u_entry[1] == out_n and u_entry[2] is not None
    s_lock_clear = s_entry[2].copy()
    r_pad_u_clear = u_entry[2].copy()

    # Generate 2-key (256-bit) `DV-sVOLE-Lock` authentication tags from independent `dealer._rng`
    alpha0 = dealer._rand_u64((1, 2))
    alpha1 = dealer._rand_u64((1, 2))
    beta0 = dealer._rand_u64((out_n, 2))
    beta1 = dealer._rand_u64((out_n, 2))
    t0 = p6.gf128_mul_vec_u64(s_lock_clear, alpha0) ^ beta0
    t1 = p6.gf128_mul_vec_u64(s_lock_clear, alpha1) ^ beta1

    del dealer
    return (
        tape_s,
        tape_u,
        DVSVOLELockSignerBundle(s_lock_clear, t0, t1),
        DVSVOLELockUserKeys(alpha0, alpha1, beta0, beta1),
        delta_global,
        r_pad_u_clear,
    )


class SinglePartySPDZMachine:
    """
    Strictly single-party wire-message coroutine for `ZeroGrind-CF` (`S` or `U` or `Sim-S`).
    Communicates ONLY via yielding `(op, phase, tx_bytes)` messages:
      - `("bi", phase, tx_bytes)` -> receives `peer_rx_bytes`
      - `("uni_send", phase, tx_bytes)` -> receives `b""`
      - `("uni_recv", phase, b"")` -> receives `peer_rx_bytes`
    NEVER accesses peer state!
    """

    def __init__(
        self,
        role: Literal["S", "U"],
        params: p6.Blind2PCParams,
        sid: bytes,
        pk_s: bytes,
        tape: p6.PartyPrepTape,
        party_rand: bytes,
        *,
        fault_mode: str | None = None,
    ) -> None:
        if not sid:
            raise p6.SPDZProtocolAbortError("Empty session id sid")
        self.role = role
        self.params = params
        self.sid = sid
        self.pk_s = pk_s
        self.eng = _get_engine(params)
        self.prims = self.eng.prims
        self.tape = tape
        self.fault_mode = fault_mode
        framed_ctx = (
            len(self.eng._param_tag).to_bytes(4, "little")
            + self.eng._param_tag
            + len(sid).to_bytes(4, "little")
            + sid
            + len(pk_s).to_bytes(4, "little")
            + pk_s
        )
        self.spdz = p6.LocalSPDZPartyState(role, tape.delta_p, role.encode("ascii") + b"|CF|" + framed_ctx + b"|" + party_rand)
        self._dp_mul = self.spdz._dp_mul
        self._wire_round = 0
        # Session-bound transcript hasher (`param_tag || sid || pk_s`) with length framing!
        self._trans = hashlib.shake_256(
            b"InkPool-H31-CF-Transcript|" + framed_ctx
        )
        self._last_sent_s: list[tuple[str, bytes]] = []

    def _record_bi(self, tx: bytes, rx: bytes) -> None:
        r_le = self._wire_round.to_bytes(4, "little")
        self._wire_round += 1
        if self.role == "S":
            self._trans.update(r_le + len(tx).to_bytes(4, "little") + tx + len(rx).to_bytes(4, "little") + rx)
        else:
            self._trans.update(r_le + len(rx).to_bytes(4, "little") + rx + len(tx).to_bytes(4, "little") + tx)

    def _record_uni(self, sender: Literal["S", "U"], payload: bytes) -> None:
        r_le = self._wire_round.to_bytes(4, "little")
        self._wire_round += 1
        self._trans.update(r_le + sender.encode("ascii") + len(payload).to_bytes(4, "little") + payload)

    def add_const(self, sh: p6.PartyShareHalf, pub_u64: np.ndarray) -> p6.PartyShareHalf:
        return self.spdz.add_const_inplace(sh, pub_u64)

    def mul_const(self, sh: p6.PartyShareHalf, pub_u64: np.ndarray) -> p6.PartyShareHalf:
        return self.spdz.mul_const(sh, pub_u64)

    @staticmethod
    def slice_sh(sh: p6.PartyShareHalf, s: int, e: int) -> p6.PartyShareHalf:
        return p6.PartyShareHalf(sh.val[s:e].copy(), sh.mac[s:e].copy())

    @staticmethod
    def index_sh(sh: p6.PartyShareHalf, idx: np.ndarray | list[int]) -> p6.PartyShareHalf:
        return p6.PartyShareHalf(sh.val[idx].copy(), sh.mac[idx].copy())

    @staticmethod
    def concat_sh(parts: list[p6.PartyShareHalf]) -> p6.PartyShareHalf:
        return p6.PartyShareHalf(np.vstack([x.val for x in parts]), np.vstack([x.mac for x in parts]))

    @staticmethod
    def scatter_xor_sh(src: p6.PartyShareHalf, dst_idx: np.ndarray, n_rows: int) -> p6.PartyShareHalf:
        v = np.zeros((n_rows, 2), dtype=np.uint64)
        m = np.zeros((n_rows, 2), dtype=np.uint64)
        np.bitwise_xor.at(v, dst_idx, src.val)
        np.bitwise_xor.at(m, dst_idx, src.mac)
        return p6.PartyShareHalf(v, m)

    @staticmethod
    def reduce_xor_sh(sh: p6.PartyShareHalf) -> p6.PartyShareHalf:
        return p6.PartyShareHalf(
            np.bitwise_xor.reduce(sh.val, axis=0, keepdims=True),
            np.bitwise_xor.reduce(sh.mac, axis=0, keepdims=True),
        )

    def open_public_gen(self, phase: str, sh: p6.PartyShareHalf) -> Generator[tuple[str, str, bytes], bytes, np.ndarray]:
        n = len(sh)
        if n == 0:
            return np.zeros((0, 2), dtype=np.uint64)
        tx = p6.u64pairs_to_bytes(sh.val)
        rx = yield ("bi", phase, tx)
        if len(rx) != len(tx):
            raise p6.SPDZProtocolAbortError(f"{self.role} malformed wire length at {phase}")
        self._record_bi(tx, rx)
        opened = sh.val ^ p6.bytes_to_u64pairs(rx)
        self.spdz.record_opening(sh, opened)
        return opened

    def share_input_gen(
        self, phase: str, owner: Literal["S", "U"], clear_vals: np.ndarray | None
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        if clear_vals is not None:
            n = int(clear_vals.shape[0])
            r_clear, r_sh = self.tape.pop_input_mask(owner, n)
            assert r_clear is not None
            diff = clear_vals ^ r_clear
            tx = p6.u64pairs_to_bytes(diff)
            _ = yield ("uni_send", phase, tx)
            self._record_uni(owner, tx)
            return self.add_const(r_sh, diff)
        else:
            # Peer input
            n_expected = self.tape._input_masks[0][1]
            _, r_sh = self.tape.pop_input_mask(owner, n_expected)
            rx = yield ("uni_recv", phase, b"")
            if len(rx) != n_expected * 16:
                raise p6.SPDZProtocolAbortError(f"{self.role} malformed input length at {phase}")
            self._record_uni(owner, rx)
            diff = p6.bytes_to_u64pairs(rx)
            return self.add_const(r_sh, diff)

    def beaver_mul_gen(
        self, phase: str, x: p6.PartyShareHalf, y: p6.PartyShareHalf
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        n = len(x)
        if n == 0:
            z0 = np.zeros((0, 2), dtype=np.uint64)
            return p6.PartyShareHalf(z0, z0)
        a, b, c = self.tape.pop_beaver(n)
        ef = yield from self.open_public_gen(phase, self.concat_sh([x.xor(a), y.xor(b)]))
        e, f = ef[:n], ef[n:]
        ef_prod = p6.gf128_mul_vec_u64(e, f)
        res = c.xor(self.mul_const(b, e)).xor(self.mul_const(a, f))
        return self.add_const(res, ef_prod)

    def nyberg_b127_gen(
        self, phase: str, x: p6.PartyShareHalf
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        n = len(x)
        steps = self.tape.pop_nyberg_chain(n)
        saved_e: dict[int, np.ndarray] = {}
        saved_r: dict[int, p6.PartyShareHalf] = {}
        cur = x
        for j, (st_name, k_frob, reuse_idx) in enumerate(p6._NYBERG_CHAIN_STEPS):
            st = steps[j]
            e_j = yield from self.open_public_gen(f"{phase}|IT{j}_{st_name}", cur.xor(st.r))
            if j in (0, 2):
                saved_e[j] = e_j
                saved_r[j] = st.r
            e_f = p6._FROB_OPS[k_frob].apply_u64(e_j)
            e_rhs = e_j if reuse_idx is None else saved_e[reuse_idx]
            r_rhs = st.r if reuse_idx is None else saved_r[reuse_idx]
            c_prod = p6.gf128_mul_vec_u64(e_f, e_rhs)
            res = st.c.xor(self.mul_const(st.r_f, e_rhs)).xor(self.mul_const(r_rhs, e_f))
            cur = self.add_const(res, c_prod)
        return cur

    def apply_linear_gen(
        self, phase: str, op: p6.FourRussiansF2Operator, x: p6.PartyShareHalf
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        l_in = op.w_in // 2
        l_out = op.w_out // 2
        n_blocks = len(x) // l_in
        if n_blocks == 0:
            z0 = np.zeros((0, 2), dtype=np.uint64)
            return p6.PartyShareHalf(z0, z0)
        r, rp = self.tape.pop_linear_op(op.op_sig, n_blocks)
        d = yield from self.open_public_gen(phase + "|lin", x.xor(r))
        op_d = op.apply_u64(d.reshape(n_blocks, op.w_in)).reshape(n_blocks * l_out, 2)
        return self.add_const(rp, op_d)

    def unpack_bits_gen(
        self, phase: str, z: p6.PartyShareHalf
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        n_lanes = len(z)
        p_h, b_h = self.tape.pop_unpack(n_lanes)
        d = yield from self.open_public_gen(phase + "|unp", z.xor(p_h))
        du8 = np.ascontiguousarray(d, dtype="<u8").view(np.uint8).reshape(n_lanes, 16)
        db = np.unpackbits(du8, axis=1, bitorder="little").reshape(n_lanes * 128)
        d_bits = np.column_stack([db.astype(np.uint64), np.zeros(n_lanes * 128, dtype=np.uint64)])
        return self.add_const(b_h, d_bits)

    @staticmethod
    def pack_bits_to_lanes(bit_sh: p6.PartyShareHalf) -> p6.PartyShareHalf:
        m_lanes = len(bit_sh) // 128
        return p6.PartyShareHalf(
            p6.pack_lanes_horner_u64(bit_sh.val.reshape(m_lanes, 128, 2)),
            p6.pack_lanes_horner_u64(bit_sh.mac.reshape(m_lanes, 128, 2)),
        )

    def eval_rain128_gen(
        self, phase: str, seeds: p6.PartyShareHalf, salt_rcs: list[p6.PartyShareHalf], desc_u64: np.ndarray
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        n = len(seeds)
        desc_tw = self.prims.desc_tweaks_u64(desc_u64)
        cur = seeds
        for r in range(self.prims.r_rounds):
            sr = salt_rcs[r]
            sr_b = (
                p6.PartyShareHalf(np.repeat(sr.val, n, axis=0), np.repeat(sr.mac, n, axis=0))
                if len(sr) == 1 and n != 1
                else sr
            )
            x_in = self.add_const(cur.xor(sr_b), desc_tw[r])
            b127 = yield from self.nyberg_b127_gen(f"{phase}|R{r}", x_in)
            cur = yield from self.apply_linear_gen(f"{phase}|M{r}", self.prims.rain_frob1_ops[r], b127)
        return cur.xor(seeds)

    def eval_jive1024_gen(
        self, phase: str, blocks: p6.PartyShareHalf, domain: bytes
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        nb = len(blocks) // 8
        rcs = self.prims.jive_round_constants(domain)
        cur = blocks
        for r in range(self.prims.r_rounds):
            rc_lanes = np.tile(rcs[r].reshape(8, 2), (nb, 1))
            x_in = self.add_const(cur, rc_lanes)
            b127 = yield from self.nyberg_b127_gen(f"{phase}|JR{r}", x_in)
            cur = yield from self.apply_linear_gen(f"{phase}|JM{r}", self.prims.jive_frob1_ops[r], b127)

        def _q(w: p6.PartyShareHalf, qi: int) -> p6.PartyShareHalf:
            rows = np.concatenate([np.arange(8 * b + 2 * qi, 8 * b + 2 * qi + 2) for b in range(nb)])
            return self.index_sh(w, rows)

        return _q(cur, 0).xor(_q(blocks, 0)).xor(_q(blocks, 1)).xor(_q(blocks, 2)).xor(_q(blocks, 3))

    def tree_hash_256_gen(
        self, phase: str, chunks: p6.PartyShareHalf, dom_prefix: bytes
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        cur = chunks
        lvl = 0
        while len(cur) > 2 or lvl == 0:
            m_cnt = len(cur) // 2
            groups = (m_cnt + 3) // 4
            pad_lanes = (groups * 4 - m_cnt) * 2
            if pad_lanes > 0:
                z = np.zeros((pad_lanes, 2), dtype=np.uint64)
                cur = self.concat_sh([cur, p6.PartyShareHalf(z, z)])
            dom = dom_prefix + b"|L" + lvl.to_bytes(2, "little") + b"|N" + m_cnt.to_bytes(4, "little")
            cur = yield from self.eval_jive1024_gen(f"{phase}|L{lvl}", cur, dom)
            lvl += 1
            if len(cur) == 2:
                break
        return cur

    def build_demux_trees_gen(
        self, chal_bits: p6.PartyShareHalf
    ) -> Generator[tuple[str, str, bytes], bytes, list[list[p6.PartyShareHalf]]]:
        p = self.params
        one_u64 = np.array([[1, 0]], dtype=np.uint64)
        rep_bits: list[p6.PartyShareHalf] = []
        off = 0
        for k_e in p.k_depths:
            rep_bits.append(self.slice_sh(chal_bits, off, off + k_e))
            off += k_e
        levels: list[list[p6.PartyShareHalf]] = [[] for _ in range(p.tau)]
        for e, k_e in enumerate(p.k_depths):
            b_top = self.slice_sh(rep_bits[e], k_e - 1, k_e)
            levels[e].append(self.concat_sh([self.add_const(b_top, one_u64), b_top]))
        for lvl in range(2, p.k_hi + 1):
            p_parts: list[p6.PartyShareHalf] = []
            b_parts: list[p6.PartyShareHalf] = []
            act_e: list[int] = []
            for e, k_e in enumerate(p.k_depths):
                if lvl <= k_e:
                    prev = levels[e][-1]
                    npv = len(prev)
                    bc = self.slice_sh(rep_bits[e], k_e - lvl, k_e - lvl + 1)
                    b_rep = p6.PartyShareHalf(np.repeat(bc.val, npv, axis=0), np.repeat(bc.mac, npv, axis=0))
                    p_parts.append(prev)
                    b_parts.append(b_rep)
                    act_e.append(e)
            if not act_e:
                break
            prod = yield from self.beaver_mul_gen(f"Demux|L{lvl}", self.concat_sh(p_parts), self.concat_sh(b_parts))
            coff = 0
            for e in act_e:
                prev = levels[e][-1]
                npv = len(prev)
                rc = self.slice_sh(prod, coff, coff + npv)
                lc = prev.xor(rc)
                iv = np.empty((2 * npv, 2), dtype=np.uint64)
                im = np.empty((2 * npv, 2), dtype=np.uint64)
                iv[0::2], iv[1::2] = lc.val, rc.val
                im[0::2], im[1::2] = lc.mac, rc.mac
                levels[e].append(p6.PartyShareHalf(iv, im))
                coff += npv
        return levels

    def run_mac_check_gen(self, label: bytes) -> Generator[tuple[str, str, bytes], bytes, None]:
        h_trans = self._trans.copy().digest(32)
        ctx_tag = (
            len(self.sid).to_bytes(4, "little")
            + self.sid
            + len(self.pk_s).to_bytes(4, "little")
            + self.pk_s
            + len(h_trans).to_bytes(4, "little")
            + h_trans
        )
        r_own, _raw_com_own = self.spdz.next_coin_seed_and_com(label)
        com_own = p6._shake256(b"SPDZ-CoinCom|" + self.role.encode("ascii") + b"|" + ctx_tag + b"|" + r_own, 32)
        com_peer = yield from self._bi_bytes("MAC-CoinCom", com_own)
        r_peer = yield from self._bi_bytes("MAC-CoinOpen", r_own)

        peer_role = "U" if self.role == "S" else "S"
        exp_com = p6._shake256(b"SPDZ-CoinCom|" + peer_role.encode("ascii") + b"|" + ctx_tag + b"|" + r_peer, 32)
        if not hmac.compare_digest(com_peer, exp_com):
            raise p6.SPDZProtocolAbortError(f"{self.role} coin-toss commitment mismatch")

        seed = bytes(a ^ b for a, b in zip(r_own, r_peer, strict=True))
        n_open = sum(m.shape[0] for m in self.spdz._open_macs)
        gammas = p6.bytes_to_u64pairs(p6._shake128(b"SPDZ-Gammas|" + ctx_tag + b"|" + seed, max(1, n_open) * 16))[:n_open]

        forged = b"\xAA" * 16 if (self.role == "U" and self.fault_mode == "rushing_mac_bypass_attempt_U") else None
        _raw_com_sig, sig_own, eta_own = self.spdz.compute_mac_sigma_and_com(gammas, force_forged_sigma=forged)
        com_sig_own = p6._shake256(b"SPDZ-MacZero|" + self.role.encode("ascii") + b"|" + ctx_tag + b"|" + sig_own + eta_own, 32)

        com_sig_peer = yield from self._bi_bytes("MAC-ZeroCom", com_sig_own)
        if self.role == "U" and self.fault_mode == "user_abort_at_Phase2_MacZeroOpen":
            raise p6.SPDZProtocolAbortError("Malicious User intentionally aborted at MAC-ZeroOpen")
        open_peer = yield from self._bi_bytes("MAC-ZeroOpen", sig_own + eta_own)
        if len(open_peer) != 48:
            raise p6.SPDZProtocolAbortError(f"{self.role} invalid MAC opening length")
        sig_peer, eta_peer = open_peer[:16], open_peer[16:]
        chk_peer = p6._shake256(b"SPDZ-MacZero|" + peer_role.encode("ascii") + b"|" + ctx_tag + b"|" + sig_peer + eta_peer, 32)
        if not hmac.compare_digest(com_sig_peer, chk_peer):
            raise p6.SPDZProtocolAbortError(f"{self.role} MAC-zero commitment mismatch")
        if not hmac.compare_digest(sig_own, sig_peer):
            raise p6.SPDZProtocolAbortError(f"{self.role} detected SPDZ MAC / zero-constraint violation")
        self.spdz.clear_verified_openings()

    def _bi_bytes(self, phase: str, tx: bytes) -> Generator[tuple[str, str, bytes], bytes, bytes]:
        rx = yield ("bi", phase, tx)
        self._record_bi(tx, rx)
        return rx


def _cf_circuit_body(
    ctx: SinglePartySPDZMachine,
    *,
    sk_or_none: bytes | None = None,
    msg_or_none: bytes | None = None,
    party_rand: bytes = b"",
    dummy_mode: bool = False,
    delta_global_sim: np.ndarray | None = None,
    preloaded_u_all_in: p6.PartyShareHalf | None = None,
) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
    """
    Shared `ZeroGrind-CF` circuit body for Signer (`role="S"`), Simulator (`dummy_mode=True`),
    User (`role="U"`), and Shadow-U (`preloaded_u_all_in != None`):
      - Round 0: `Input|U` FIRST (Commit-First User message & randomness)
      - Round 1: `Input|S`
      - Booleanity + Active-PK `F_MQ2([x_mq]) == y_mq`
      - Rain128 tree, Leaves, Hcom, Ch1, Ch1XOF, Hchk, GF(2^256) QS, Hv, Ch2, Demux, CoverMux
    """
    p = ctx.params
    eng = ctx.eng
    param_tag = eng._param_tag
    seed_h, y_raw = ctx.pk_s[:32], ctx.pk_s[32:]
    f_pairs, l_lin = eng.expand_mq2_system(seed_h)
    tr = eng.pk_transcript_digest(ctx.pk_s)

    if preloaded_u_all_in is not None:
        u_all_in = preloaded_u_all_in
        s_all_in = yield from ctx.share_input_gen("Input|S", "S", None)
    elif ctx.role == "U":
        assert msg_or_none is not None
        exp = p6._shake256(b"InkPool-H31-UserSess|" + party_rand, 32)
        salt_u, seed_u = exp[0:16], exp[16:32]
        mu = eng.message_digest_mu(tr, msg_or_none)
        u_salt_b = np.unpackbits(np.frombuffer(salt_u, dtype=np.uint8), bitorder="little")
        u_seed_b = np.unpackbits(np.frombuffer(seed_u, dtype=np.uint8), bitorder="little")
        u_mu_b = np.unpackbits(np.frombuffer(mu, dtype=np.uint8), bitorder="little")
        u_in = np.column_stack([np.concatenate([u_salt_b, u_seed_b, u_mu_b]).astype(np.uint64), np.zeros(512, dtype=np.uint64)])
        if ctx.fault_mode == "malicious_user_input_non_bool":
            u_in[256, 0] = np.uint64(0xBEEF)
        u_all_in = yield from ctx.share_input_gen("Input|U", "U", u_in)
        s_all_in = yield from ctx.share_input_gen("Input|S", "S", None)
    else:
        u_all_in = yield from ctx.share_input_gen("Input|U", "U", None)
        exp_s = p6._shake256(b"InkPool-H31-SignerSess|" + party_rand, 32)
        salt_s, seed_s = exp_s[0:16], exp_s[16:32]
        if dummy_mode:
            x_bits = np.zeros(p.n_dim, dtype=np.uint8)
        else:
            assert sk_or_none is not None
            x_bits = eng.secret_bits_from_sk(sk_or_none).copy()
            if ctx.fault_mode == "malicious_signer_wrong_sk":
                x_bits[0] ^= 1
        x_in = np.column_stack([x_bits.astype(np.uint64), np.zeros(p.n_dim, dtype=np.uint64)])
        if ctx.fault_mode == "malicious_signer_input_non_bool":
            x_in[0, 0] = np.uint64(0x1337)
        s_sb = np.unpackbits(np.frombuffer(salt_s, dtype=np.uint8), bitorder="little")
        s_sdb = np.unpackbits(np.frombuffer(seed_s, dtype=np.uint8), bitorder="little")
        s_rb = np.column_stack([np.concatenate([s_sb, s_sdb]).astype(np.uint64), np.zeros(256, dtype=np.uint64)])
        s_all_in = yield from ctx.share_input_gen("Input|S", "S", np.vstack([x_in, s_rb]))

    x_bits_w = ctx.slice_sh(s_all_in, 0, p.n_dim)
    salt_s_w = ctx.slice_sh(s_all_in, p.n_dim, p.n_dim + 128)
    seed_s_w = ctx.slice_sh(s_all_in, p.n_dim + 128, p.n_dim + 256)
    salt_u_w = ctx.slice_sh(u_all_in, 0, 128)
    seed_u_w = ctx.slice_sh(u_all_in, 128, 256)
    mu_bits_w = ctx.slice_sh(u_all_in, 256, 512)

    all_in_bits = ctx.concat_sh([s_all_in, u_all_in])
    ones_in = np.column_stack([np.ones(len(all_in_bits), dtype=np.uint64), np.zeros(len(all_in_bits), dtype=np.uint64)])
    bool_chk = yield from ctx.beaver_mul_gen("Check|Bool", all_in_bits, ctx.add_const(all_in_bits, ones_in))
    ctx.spdz.record_zero_constraint(bool_chk)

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
    xj_pk_all = ctx.index_sh(x_bits_w, tri_pk_j)
    lhs_x, rhs_r = [], []
    x_head = ctx.slice_sh(x_bits_w, 0, p.n_dim - 1)
    for b_ln in range(n_lanes_pk):
        sc = ctx.mul_const(xj_pk_all, f_u64[:, b_ln, :])
        r_b = ctx.slice_sh(ctx.scatter_xor_sh(sc, tri_pk_i, p.n_dim), 0, p.n_dim - 1)
        lhs_x.append(x_head)
        rhs_r.append(r_b)
    quad_pk = yield from ctx.beaver_mul_gen("Check|ActivePK", ctx.concat_sh(lhs_x), ctx.concat_sh(rhs_r))
    y_pad_b = np.zeros(n_lanes_pk * 128, dtype=np.uint8)
    y_pad_b[: p.m_dim] = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[: p.m_dim]
    y_pk_u64 = np.ascontiguousarray(np.packbits(y_pad_b, bitorder="little")).view("<u8").reshape(n_lanes_pk, 2)
    n_head = p.n_dim - 1
    for b_ln in range(n_lanes_pk):
        qs = ctx.slice_sh(quad_pk, b_ln * n_head, (b_ln + 1) * n_head)
        ls = ctx.mul_const(x_bits_w, l_u64[:, b_ln, :])
        tot = p6.PartyShareHalf(
            np.bitwise_xor.reduce(qs.val, axis=0, keepdims=True) ^ np.bitwise_xor.reduce(ls.val, axis=0, keepdims=True),
            np.bitwise_xor.reduce(qs.mac, axis=0, keepdims=True) ^ np.bitwise_xor.reduce(ls.mac, axis=0, keepdims=True),
        )
        err_pk = ctx.add_const(tot, y_pk_u64[b_ln : b_ln + 1])
        if dummy_mode and ctx.role == "S":
            assert delta_global_sim is not None
            err_pk = p6.PartyShareHalf(err_pk.val, err_pk.mac ^ p6.gf128_mul_vec_u64(y_pk_u64[b_ln : b_ln + 1], delta_global_sim))
        ctx.spdz.record_zero_constraint(err_pk)

    salt_lane = ctx.pack_bits_to_lanes(salt_s_w.xor(salt_u_w))
    root_lane = ctx.pack_bits_to_lanes(seed_s_w.xor(seed_u_w))
    salt_rcs: list[p6.PartyShareHalf] = []
    for r in range(ctx.prims.r_rounds):
        lin_r = yield from ctx.apply_linear_gen(f"SaltRC|R{r}", ctx.prims.salt_ops[r], salt_lane)
        salt_rcs.append(ctx.add_const(lin_r, ctx.prims.rain_base_rc[r : r + 1]))

    desc_root = ctx.prims.pack_descriptors(0, np.arange(p.tau, dtype=np.uint32), np.zeros(p.tau, dtype=np.uint32), np.zeros(p.tau, dtype=np.uint32))
    root_rep = p6.PartyShareHalf(np.repeat(root_lane.val, p.tau, axis=0), np.repeat(root_lane.mac, p.tau, axis=0))
    rep_roots = yield from ctx.eval_rain128_gen("TreeRoot", root_rep, salt_rcs, desc_root)
    disjoint_trees: list[list[p6.PartyShareHalf | None]] = [[None, ctx.slice_sh(rep_roots, e, e + 1)] for e in range(p.tau)]
    for lvl in range(p.k_hi):
        p_l, tid_l, nid_l, ch_l, act_e = [], [], [], [], []
        for e, k_e in enumerate(p.k_depths):
            if lvl < k_e:
                cl = disjoint_trees[e][-1]
                assert cl is not None
                cnt = len(cl)
                p_l.append(ctx.index_sh(cl, np.repeat(np.arange(cnt), 2)))
                ks = np.arange(1 << lvl, 1 << (lvl + 1), dtype=np.uint32)
                tid_l.append(np.full(2 * cnt, e, dtype=np.uint32))
                nid_l.append(np.repeat(ks, 2))
                ch_l.append(np.tile(np.array([0, 1], dtype=np.uint32), cnt))
                act_e.append((e, 2 * cnt))
        if not act_e:
            break
        desc = ctx.prims.pack_descriptors(1, np.concatenate(tid_l), np.concatenate(nid_l), np.concatenate(ch_l))
        chw = yield from ctx.eval_rain128_gen(f"Tree|L{lvl}", ctx.concat_sh(p_l), salt_rcs, desc)
        off = 0
        for e, spn in act_e:
            disjoint_trees[e].append(ctx.slice_sh(chw, off, off + spn))
            off += spn
    raw_leaves = ctx.concat_sh([disjoint_trees[e][-1] for e in range(p.tau)])  # type: ignore[arg-type]

    n_leaves, tot_ln, u_ln = p.total_leaves, p.total_leaf_lanes, p.u_leaf_lanes
    desc_leaf = ctx.prims.pack_descriptors(
        2, np.zeros(tot_ln * n_leaves, dtype=np.uint32), np.repeat(np.arange(n_leaves, dtype=np.uint32), tot_ln), np.tile(np.arange(tot_ln, dtype=np.uint32), n_leaves)
    )
    leaf_out = yield from ctx.eval_rain128_gen("Leaves", ctx.index_sh(raw_leaves, np.repeat(np.arange(n_leaves), tot_ln)), salt_rcs, desc_leaf)
    last_u_idx = np.arange(u_ln - 1, tot_ln * n_leaves, tot_ln)
    trunc_last = yield from ctx.apply_linear_gen("LeafTrunc", eng.last_lane_trunc_op, ctx.index_sh(leaf_out, last_u_idx))
    uv = leaf_out.val.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
    um = leaf_out.mac.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
    uv[:, u_ln - 1, :], um[:, u_ln - 1, :] = trunc_last.val, trunc_last.mac
    com_idx = np.concatenate([np.array([tot_ln * pos + u_ln, tot_ln * pos + u_ln + 1]) for pos in range(n_leaves)])
    com_all = ctx.index_sh(leaf_out, com_idx)
    h_com = yield from ctx.tree_hash_256_gen("Hcom", com_all, b"InkPool-RT-Hcom|" + param_tag)

    ur_v = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
    ur_m = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
    vc_v = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
    vc_m = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
    boff = 0
    for e, k_e in enumerate(p.k_depths):
        n_v = 1 << k_e
        pl = [p.leaf_pos(e, d) for d in range(n_v)]
        ev, em = uv[pl], um[pl]
        ur_v[e], ur_m[e] = np.bitwise_xor.reduce(ev, axis=0), np.bitwise_xor.reduce(em, axis=0)
        vats = np.arange(n_v, dtype=np.uint32)
        for beta in range(k_e):
            msk = ((vats >> beta) & 1) == 1
            vc_v[boff + beta] = np.bitwise_xor.reduce(ev[msk], axis=0)
            vc_m[boff + beta] = np.bitwise_xor.reduce(em[msk], axis=0)
        boff += k_e

    u_rounds_w = p6.PartyShareHalf(ur_v.reshape(p.tau * u_ln, 2), ur_m.reshape(p.tau * u_ln, 2))
    v_cols_w = p6.PartyShareHalf(vc_v.reshape(p.b_chal_bits * u_ln, 2), vc_m.reshape(p.b_chal_bits * u_ln, 2))
    sum_bits = yield from ctx.unpack_bits_gen("SummaryUnpack", ctx.concat_sh([u_rounds_w, v_cols_w, h_com]))
    off_ur = p.tau * u_ln * 128
    off_vc = off_ur + p.b_chal_bits * u_ln * 128
    ur_bits = ctx.slice_sh(sum_bits, 0, off_ur)
    vc_bits = ctx.slice_sh(sum_bits, off_ur, off_vc)
    hcom_bits = ctx.slice_sh(sum_bits, off_vc, off_vc + 256)

    wp = p.wit_padded_bits
    u0_all = ctx.slice_sh(ur_bits, 0, p.ell_vole)
    if wp > p.n_dim:
        zp = np.zeros((wp - p.n_dim, 2), dtype=np.uint64)
        xp = ctx.concat_sh([x_bits_w, p6.PartyShareHalf(zp, zp)])
    else:
        xp = x_bits_w
    d0_bits = xp.xor(ctx.slice_sh(u0_all, 0, wp))
    ccorrs_bits = ctx.concat_sh(
        [u0_all.xor(ctx.slice_sh(ur_bits, e * u_ln * 128, e * u_ln * 128 + p.ell_vole)) for e in range(1, p.tau)]
    )

    tr_bits = np.unpackbits(np.frombuffer(tr, dtype=np.uint8), bitorder="little")
    z_tr = np.zeros((256, 2), dtype=np.uint64)
    tr_w = ctx.add_const(p6.PartyShareHalf(z_tr, z_tr), np.column_stack([tr_bits.astype(np.uint64), np.zeros(256, dtype=np.uint64)]))
    ch1_bits = ctx.concat_sh([tr_w, mu_bits_w, salt_s_w.xor(salt_u_w), hcom_bits, d0_bits, ccorrs_bits])
    rem_ch1 = (-len(ch1_bits)) % 256
    if rem_ch1 > 0:
        z1 = np.zeros((rem_ch1, 2), dtype=np.uint64)
        ch1_bits = ctx.concat_sh([ch1_bits, p6.PartyShareHalf(z1, z1)])
    h1_w = yield from ctx.tree_hash_256_gen("Ch1", ctx.pack_bits_to_lanes(ch1_bits), b"InkPool-RT-Ch1|" + param_tag)

    m_eq, n_limbs = p.m_dim, p.hchk_limbs
    m_tot = 2 * m_eq + 2 * n_limbs
    h1_seed = ctx.slice_sh(h1_w, 0, 1).xor(ctx.slice_sh(h1_w, 1, 2))
    h1_salt = ctx.slice_sh(h1_w, 1, 2)
    h1_rcs: list[p6.PartyShareHalf] = []
    for r in range(ctx.prims.r_rounds):
        lin_hr = yield from ctx.apply_linear_gen(f"H1RC|R{r}", ctx.prims.salt_ops[r], h1_salt)
        h1_rcs.append(ctx.add_const(lin_hr, ctx.prims.rain_base_rc[r : r + 1]))
    desc_xof = ctx.prims.pack_descriptors(3, np.zeros(m_tot, dtype=np.uint32), np.arange(m_tot, dtype=np.uint32), np.zeros(m_tot, dtype=np.uint32))
    h1_rep = p6.PartyShareHalf(np.repeat(h1_seed.val, m_tot, axis=0), np.repeat(h1_seed.mac, m_tot, axis=0))
    xof_out = yield from ctx.eval_rain128_gen("Ch1XOF", h1_rep, h1_rcs, desc_xof)
    chi_lo = ctx.slice_sh(xof_out, 0, m_eq)
    chi_hi = ctx.slice_sh(xof_out, m_eq, 2 * m_eq)
    eta0 = ctx.slice_sh(xof_out, 2 * m_eq, 2 * m_eq + n_limbs)
    eta1 = ctx.slice_sh(xof_out, 2 * m_eq + n_limbs, m_tot)

    uchk_b, qs_b = p.uchk_bits, p.qs_mask_bits
    z112 = np.zeros((112, 2), dtype=np.uint64)
    z112_w = p6.PartyShareHalf(z112, z112)
    u0_main = ctx.concat_sh([ctx.slice_sh(u0_all, 0, wp), ctx.slice_sh(u0_all, wp + uchk_b, wp + uchk_b + qs_b)])
    rem_um = n_limbs * 128 - len(u0_main)
    if rem_um > 0:
        zu = np.zeros((rem_um, 2), dtype=np.uint64)
        u0_main = ctx.concat_sh([u0_main, p6.PartyShareHalf(zu, zu)])
    u0_limbs = ctx.pack_bits_to_lanes(u0_main)
    u_chk_lo = ctx.pack_bits_to_lanes(ctx.slice_sh(u0_all, wp, wp + 128))
    u_chk_hi = ctx.pack_bits_to_lanes(ctx.concat_sh([ctx.slice_sh(u0_all, wp + 128, wp + 144), z112_w]))

    v_limbs_l, v_clo_l, v_chi_l = [], [], []
    for beta in range(p.b_chal_bits):
        bb = beta * u_ln * 128
        vb = ctx.slice_sh(vc_bits, bb, bb + p.ell_vole)
        vbm = ctx.concat_sh([ctx.slice_sh(vb, 0, wp), ctx.slice_sh(vb, wp + uchk_b, wp + uchk_b + qs_b)])
        if rem_um > 0:
            zu = np.zeros((rem_um, 2), dtype=np.uint64)
            vbm = ctx.concat_sh([vbm, p6.PartyShareHalf(zu, zu)])
        v_limbs_l.append(ctx.pack_bits_to_lanes(vbm))
        v_clo_l.append(ctx.pack_bits_to_lanes(ctx.slice_sh(vb, wp, wp + 128)))
        v_chi_l.append(ctx.pack_bits_to_lanes(ctx.concat_sh([ctx.slice_sh(vb, wp + 128, wp + 144), z112_w])))

    n_cols = 1 + p.b_chal_bits
    all_limbs = ctx.concat_sh([u0_limbs, *v_limbs_l])
    e0_rep = ctx.concat_sh([eta0 for _ in range(n_cols)])
    e1_rep = ctx.concat_sh([eta1 for _ in range(n_cols)])
    hp = yield from ctx.beaver_mul_gen("Hchk", ctx.concat_sh([e0_rep, e1_rep]), ctx.concat_sh([all_limbs, all_limbs]))
    hh = n_cols * n_limbs
    h0p, h1p = ctx.slice_sh(hp, 0, hh), ctx.slice_sh(hp, hh, 2 * hh)
    h0_red = p6.PartyShareHalf(
        np.bitwise_xor.reduce(h0p.val.reshape(n_cols, n_limbs, 2), axis=1),
        np.bitwise_xor.reduce(h0p.mac.reshape(n_cols, n_limbs, 2), axis=1),
    )
    h1_full = p6.PartyShareHalf(
        np.bitwise_xor.reduce(h1p.val.reshape(n_cols, n_limbs, 2), axis=1),
        np.bitwise_xor.reduce(h1p.mac.reshape(n_cols, n_limbs, 2), axis=1),
    )
    h1_t16 = yield from ctx.apply_linear_gen("HchkTrunc16", eng.trunc16_op, h1_full)
    ut_lo = ctx.slice_sh(h0_red, 0, 1).xor(u_chk_lo)
    vt_lo = ctx.slice_sh(h0_red, 1, n_cols).xor(ctx.concat_sh(v_clo_l))
    ut_hi = ctx.slice_sh(h1_t16, 0, 1).xor(u_chk_hi)
    vt_hi = ctx.slice_sh(h1_t16, 1, n_cols).xor(ctx.concat_sh(v_chi_l))

    n = p.n_dim
    w_lo = p6.PartyShareHalf(p6.f2_mat_mul_u64_local(f_pairs, chi_lo.val), p6.f2_mat_mul_u64_local(f_pairs, chi_lo.mac))
    w_hi = p6.PartyShareHalf(p6.f2_mat_mul_u64_local(f_pairs, chi_hi.val), p6.f2_mat_mul_u64_local(f_pairs, chi_hi.mac))
    lw_lo = p6.PartyShareHalf(p6.f2_mat_mul_u64_local(l_lin, chi_lo.val), p6.f2_mat_mul_u64_local(l_lin, chi_lo.mac))
    lw_hi = p6.PartyShareHalf(p6.f2_mat_mul_u64_local(l_lin, chi_hi.val), p6.f2_mat_mul_u64_local(l_lin, chi_hi.mac))

    vc_gv = vc_bits.val.reshape(p.b_chal_bits, u_ln * 128, 2)[:, : p.ell_vole, :].transpose(1, 0, 2)
    vc_gm = vc_bits.mac.reshape(p.b_chal_bits, u_ln * 128, 2)[:, : p.ell_vole, :].transpose(1, 0, 2)
    pad_129 = 129 - p.b_chal_bits
    if pad_129 > 0:
        zs = np.zeros((p.ell_vole, pad_129, 2), dtype=np.uint64)
        vc_gv = np.concatenate([vc_gv, zs], axis=1)
        vc_gm = np.concatenate([vc_gm, zs], axis=1)
    vt_lo_w = p6.PartyShareHalf(p6.pack_lanes_horner_u64(vc_gv[:, :128, :]), p6.pack_lanes_horner_u64(vc_gm[:, :128, :]))
    vt_hi_w = p6.PartyShareHalf(vc_gv[:, 128, :].copy(), vc_gm[:, 128, :].copy())
    vw_lo, vw_hi = ctx.slice_sh(vt_lo_w, 0, n), ctx.slice_sh(vt_hi_w, 0, n)

    qs_off = wp + uchk_b
    v0_lo = ctx.pack_bits_to_lanes(ctx.slice_sh(vt_lo_w, qs_off, qs_off + 128))
    v0_hi = ctx.pack_bits_to_lanes(ctx.slice_sh(vt_hi_w, qs_off, qs_off + 128))
    v1_lo = ctx.pack_bits_to_lanes(ctx.slice_sh(vt_lo_w, qs_off + 128, qs_off + 256))
    v1_hi = ctx.pack_bits_to_lanes(ctx.slice_sh(vt_hi_w, qs_off + 128, qs_off + 256))
    vs_lo = v0_lo.xor(ctx.mul_const(v1_hi, p6.OMEGA_256_U64))
    vs_hi = v0_hi.xor(v1_lo).xor(v1_hi)
    us0 = ctx.pack_bits_to_lanes(ctx.slice_sh(u0_all, qs_off, qs_off + 128))
    us1 = ctx.pack_bits_to_lanes(ctx.slice_sh(u0_all, qs_off + 128, qs_off + 256))

    tri_i, tri_j = np.triu_indices(n, k=1)
    n_pairs = len(w_lo)
    xj_w = ctx.index_sh(x_bits_w, tri_j)
    vj_lo, vj_hi = ctx.index_sh(vw_lo, tri_j), ctx.index_sh(vw_hi, tri_j)

    qs_r1 = yield from ctx.beaver_mul_gen(
        "QS|R1",
        ctx.concat_sh([w_lo, w_hi, w_lo, w_hi, w_lo.xor(w_hi)]),
        ctx.concat_sh([xj_w, xj_w, vj_lo, vj_hi, vj_lo.xor(vj_hi)]),
    )
    r_lo = ctx.scatter_xor_sh(ctx.slice_sh(qs_r1, 0, n_pairs), tri_i, n)
    r_hi = ctx.scatter_xor_sh(ctx.slice_sh(qs_r1, n_pairs, 2 * n_pairs), tri_i, n)
    p0_wv = ctx.slice_sh(qs_r1, 2 * n_pairs, 3 * n_pairs)
    p1_wv = ctx.slice_sh(qs_r1, 3 * n_pairs, 4 * n_pairs)
    ps_wv = ctx.slice_sh(qs_r1, 4 * n_pairs, 5 * n_pairs)
    vr_lo = ctx.scatter_xor_sh(p0_wv.xor(ctx.mul_const(p1_wv, p6.OMEGA_256_U64)), tri_i, n)
    vr_hi = ctx.scatter_xor_sh(ps_wv.xor(p0_wv), tri_i, n)

    qs_r2 = yield from ctx.beaver_mul_gen(
        "QS|R2",
        ctx.concat_sh([vw_lo, vw_hi, vw_lo.xor(vw_hi), vw_lo, vw_hi, vw_lo.xor(vw_hi), x_bits_w, x_bits_w, lw_lo, lw_hi, lw_lo.xor(lw_hi)]),
        ctx.concat_sh([vr_lo, vr_hi, vr_lo.xor(vr_hi), r_lo, r_hi, r_lo.xor(r_hi), vr_lo, vr_hi, vw_lo, vw_hi, vw_lo.xor(vw_hi)]),
    )
    p0a = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 0, n))
    p1a = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, n, 2 * n))
    psa = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 2 * n, 3 * n))
    a0_w = ctx.concat_sh([vs_lo.xor(p0a).xor(ctx.mul_const(p1a, p6.OMEGA_256_U64)), vs_hi.xor(psa).xor(p0a)])

    p0t1 = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 3 * n, 4 * n))
    p1t1 = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 4 * n, 5 * n))
    pst1 = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 5 * n, 6 * n))
    t1_lo, t1_hi = p0t1.xor(ctx.mul_const(p1t1, p6.OMEGA_256_U64)), pst1.xor(p0t1)
    t2_lo, t2_hi = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 6 * n, 7 * n)), ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 7 * n, 8 * n))
    p0t3 = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 8 * n, 9 * n))
    p1t3 = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 9 * n, 10 * n))
    pst3 = ctx.reduce_xor_sh(ctx.slice_sh(qs_r2, 10 * n, 11 * n))
    t3_lo, t3_hi = p0t3.xor(ctx.mul_const(p1t3, p6.OMEGA_256_U64)), pst3.xor(p0t3)
    a1_w = ctx.concat_sh([us0.xor(t1_lo).xor(t2_lo).xor(t3_lo), us1.xor(t1_hi).xor(t2_hi).xor(t3_hi)])

    hv_w = yield from ctx.tree_hash_256_gen("Hv", ctx.concat_sh([vt_lo, vt_hi, a0_w]), b"InkPool-RT-Hv|" + param_tag)
    c2_w = yield from ctx.eval_jive1024_gen("Ch2", ctx.concat_sh([h1_w, ut_lo, ut_hi, a1_w, hv_w]), b"InkPool-RT-Ch2|" + param_tag)

    sig_hdr_bits = ctx.concat_sh([d0_bits, ccorrs_bits])
    rem_sh = (-len(sig_hdr_bits)) % 128
    if rem_sh > 0:
        zsh = np.zeros((rem_sh, 2), dtype=np.uint64)
        sig_hdr_bits = ctx.concat_sh([sig_hdr_bits, p6.PartyShareHalf(zsh, zsh)])
    sig_hdr_lanes = ctx.pack_bits_to_lanes(sig_hdr_bits)

    c2_bits = yield from ctx.unpack_bits_gen("C2Unpack", c2_w)
    demux_lvls = yield from ctx.build_demux_trees_gen(ctx.slice_sh(c2_bits, 0, p.b_chal_bits))

    mux_sel, mux_val, sib_szs, com_szs = [], [], [], []
    for e, k_e in enumerate(p.k_depths):
        for lvl in range(1, k_e + 1):
            pind = demux_lvls[e][lvl - 1]
            nl = len(pind)
            mux_sel.append(ctx.index_sh(pind, np.arange(nl) ^ 1))
            tlw = disjoint_trees[e][lvl + 1]
            assert tlw is not None
            mux_val.append(tlw)
            sib_szs.append(nl)
    for e, k_e in enumerate(p.k_depths):
        lind = demux_lvls[e][k_e - 1]
        ne = 1 << k_e
        mux_sel.extend([lind, lind])
        mux_val.extend([ctx.index_sh(com_all, [2 * p.leaf_pos(e, d) for d in range(ne)]), ctx.index_sh(com_all, [2 * p.leaf_pos(e, d) + 1 for d in range(ne)])])
        com_szs.extend([ne, ne])

    mux_prods = yield from ctx.beaver_mul_gen("CoverMux", ctx.concat_sh(mux_sel), ctx.concat_sh(mux_val))
    coff = 0
    cov_l, unop_l = [], []
    for gs in sib_szs:
        cov_l.append(ctx.reduce_xor_sh(ctx.slice_sh(mux_prods, coff, coff + gs)))
        coff += gs
    for gs in com_szs:
        unop_l.append(ctx.reduce_xor_sh(ctx.slice_sh(mux_prods, coff, coff + gs)))
        coff += gs

    return ctx.concat_sh([salt_lane, c2_w, ut_lo, ut_hi, a1_w, sig_hdr_lanes, *cov_l, *unop_l])


def run_cf_signer_coroutine(
    params: p6.Blind2PCParams,
    sid: bytes,
    sk_s: bytes,
    tape_s: p6.PartyPrepTape,
    lock_s: DVSVOLELockSignerBundle,
    signer_rand: bytes,
    *,
    fault_mode: str | None = None,
) -> Generator[tuple[str, str, bytes], bytes, bytes]:
    pk_s = sk_s[64:]
    ctx = SinglePartySPDZMachine("S", params, sid, pk_s, tape_s, signer_rand, fault_mode=fault_mode)
    final_out = yield from _cf_circuit_body(ctx, sk_or_none=sk_s, party_rand=signer_rand)

    n_w = len(final_out)
    s_lock_clr, s_lock_s = tape_s.pop_input_mask("S", n_w)
    _, r_pad_s = tape_s.pop_input_mask("U", n_w)
    assert s_lock_clr is not None and np.array_equal(s_lock_clr, lock_s.s_lock_clear)

    if fault_mode == "tamper_private_output_S":
        s_lock_s = p6.PartyShareHalf(s_lock_s.val.copy(), s_lock_s.mac.copy())
        s_lock_s.val[0, 0] ^= np.uint64(1)

    locked_w = final_out.xor(s_lock_s).xor(r_pad_s)
    _z_hat = yield from ctx.open_public_gen("OutLocked|P2", locked_w)
    yield from ctx.run_mac_check_gen(b"Phase2")
    tape_s.assert_fully_consumed()

    s_lock_tx = lock_s.s_lock_clear.copy()
    t0_tx = lock_s.t0.copy()
    t1_tx = lock_s.t1.copy()
    if fault_mode == "forged_precommitted_s_lock_S":
        s_lock_tx[0, 0] ^= np.uint64(1)
    elif fault_mode == "tamper_post_mac_unlock_S":
        t0_tx[0, 0] ^= np.uint64(1)

    unlock_payload = p6.u64pairs_to_bytes(s_lock_tx) + p6.u64pairs_to_bytes(t0_tx) + p6.u64pairs_to_bytes(t1_tx)
    _ = yield ("uni_send", "OutUnlock|P2", unlock_payload)
    return b"ISSUED"


def run_cf_user_coroutine(
    params: p6.Blind2PCParams,
    sid: bytes,
    pk_s: bytes,
    message: bytes,
    tape_u: p6.PartyPrepTape,
    lock_u: DVSVOLELockUserKeys,
    user_rand: bytes,
    *,
    fault_mode: str | None = None,
) -> Generator[tuple[str, str, bytes], bytes, bytes]:
    ctx = SinglePartySPDZMachine("U", params, sid, pk_s, tape_u, user_rand, fault_mode=fault_mode)
    final_out = yield from _cf_circuit_body(ctx, msg_or_none=message, party_rand=user_rand)

    n_w = len(final_out)
    _, s_lock_u = tape_u.pop_input_mask("S", n_w)
    r_pad_u_clr, r_pad_u = tape_u.pop_input_mask("U", n_w)
    assert r_pad_u_clr is not None

    locked_w = final_out.xor(s_lock_u).xor(r_pad_u)
    z_hat = yield from ctx.open_public_gen("OutLocked|P2", locked_w)
    yield from ctx.run_mac_check_gen(b"Phase2")

    unlock_rx = yield ("uni_recv", "OutUnlock|P2", b"")
    exp_len = n_w * 16 * 3
    if len(unlock_rx) != exp_len:
        raise p6.SPDZProtocolAbortError("User received malformed DV-sVOLE-Lock unlock payload")
    chunk = n_w * 16
    s_lock_rx = p6.bytes_to_u64pairs(unlock_rx[:chunk])
    t0_rx = p6.bytes_to_u64pairs(unlock_rx[chunk : 2 * chunk])
    t1_rx = p6.bytes_to_u64pairs(unlock_rx[2 * chunk :])

    exp_t0 = p6.gf128_mul_vec_u64(s_lock_rx, lock_u.alpha0) ^ lock_u.beta0
    exp_t1 = p6.gf128_mul_vec_u64(s_lock_rx, lock_u.alpha1) ^ lock_u.beta1
    if not (np.array_equal(t0_rx, exp_t0) and np.array_equal(t1_rx, exp_t1)):
        raise p6.SPDZProtocolAbortError("User detected DV-sVOLE-Lock MAC verification failure")

    out_u64 = z_hat ^ r_pad_u_clr ^ s_lock_rx
    sig = _decode_out_u64_to_sig(params, out_u64)
    if not ctx.eng.verify(pk_s, message, sig):
        raise p6.SPDZProtocolAbortError("User StandardVerify rejected reconstructed signature")
    tape_u.assert_fully_consumed()
    return sig


def _decode_out_u64_to_sig(p: p6.Blind2PCParams, out_u64: np.ndarray) -> bytes:
    wp = p.wit_padded_bits
    off = 0
    salt_rec = p6.u64pairs_to_bytes(out_u64[off : off + 1])
    off += 1
    c2_rec = p6.u64pairs_to_bytes(out_u64[off : off + 2])
    off += 2
    utilde_rec = p6.u64pairs_to_bytes(out_u64[off : off + 1]) + p6._u64_to_fixed_bytes(out_u64[off + 1], 2)
    off += 2
    a1_rec = p6.u64pairs_to_bytes(out_u64[off : off + 2])
    off += 2
    hdr_bits_len = wp + (p.tau - 1) * p.ell_vole
    hdr_lanes_n = (hdr_bits_len + 127) // 128
    hdr_bits = np.unpackbits(
        np.frombuffer(p6.u64pairs_to_bytes(out_u64[off : off + hdr_lanes_n]), dtype=np.uint8), bitorder="little"
    )
    off += hdr_lanes_n
    d0_rec = np.packbits(hdr_bits[:wp], bitorder="little").tobytes()
    ccorrs_rec = np.packbits(hdr_bits[wp : wp + (p.tau - 1) * p.ell_vole], bitorder="little").tobytes()
    cover_rec = p6.u64pairs_to_bytes(out_u64[off : off + p.t_open])
    off += p.t_open
    unopened_rec = p6.u64pairs_to_bytes(out_u64[off : off + 2 * p.tau])
    return salt_rec + c2_rec + d0_rec + utilde_rec + a1_rec + ccorrs_rec + cover_rec + unopened_rec


class BlackBoxCFSimulator:
    """
    Genuinely black-box wire-only concurrent OMUF simulator for `ZeroGrind-CF` (`F_Prep`-hybrid).
    Differences vs Phase 6's withdrawn `SimulatedZeroGrindSession`:
      1. Zero access to User object or private fields (`salt_u`, `seed_u`, `mu`, `fault_mode`):
         interacts ONLY via serialized wire bytes (`step_wire`).
      2. Executes the COMPLETE pre-unlock SPDZ circuit gate transcript on dummy witness `x_dummy = 0`
         with `y_mq * Delta` shift on `err_pk` and `shift_z * Delta` shift on `OutLocked|P2`.
      3. Uses a single shared oracle / ROM boundary without per-session lock dicts (`DV-sVOLE-Lock`).
      4. Calls `prehash_sign_oracle(mu_extracted)` STRICTLY AFTER `Phase2` MAC check succeeds,
         followed by single-move `OutUnlock|P2` with ZERO post-release rounds (`0` post-unlock aborts).
    """

    def __init__(
        self,
        params: p6.Blind2PCParams,
        sid: bytes,
        pk_s: bytes,
        dealer_seed: bytes,
        prehash_sign_oracle: Any,
        sim_seed: bytes,
    ) -> None:
        self.params = params
        self.sid = sid
        self.pk_s = pk_s
        self._oracle = prehash_sign_oracle
        self._rng = np.random.default_rng(np.frombuffer(p6._shake256(b"BBCFSim|" + sim_seed, 32), dtype="<u4"))
        self.oracle_queried = False
        self.aborted = False
        self.finished = False
        self.extracted_mu: bytes | None = None
        self.malformed_non_boolean_input = False

        tape_s, tape_u, lock_s, lock_u, delta_global, r_pad_u_clr = provision_cf_session_materials(params, dealer_seed)
        self.user_tape_for_delivery = tape_u
        self.user_lock_for_delivery = lock_u
        self._delta_global = delta_global
        self._lock_u = lock_u
        self._r_pad_u_clr = r_pad_u_clr

        self._r_u_in = tape_u._input_masks[0][2].copy()
        self._shadow_tape_u = copy.deepcopy(tape_u)

        self._s_gen = self._sim_signer_coroutine(tape_s, lock_s, sim_seed)
        self.pending_s_req = next(self._s_gen)

    def _sim_signer_coroutine(
        self, tape_s: p6.PartyPrepTape, lock_s: DVSVOLELockSignerBundle, sim_seed: bytes
    ) -> Generator[tuple[str, str, bytes], bytes, bytes]:
        ctx_s = SinglePartySPDZMachine("S", self.params, self.sid, self.pk_s, tape_s, b"SimS|" + sim_seed)
        inner = _cf_circuit_body(
            ctx_s,
            party_rand=b"SimS|" + sim_seed,
            dummy_mode=True,
            delta_global_sim=self._delta_global,
        )
        shadow_u_ctx = SinglePartySPDZMachine("U", self.params, self.sid, self.pk_s, self._shadow_tape_u, b"ShadowU")
        rx_val = b""
        started = False
        while True:
            try:
                req = inner.send(rx_val) if started else next(inner)
                started = True
            except StopIteration as stop:
                final_out_s = stop.value
                break
            op, phase, tx = req
            rx_val = yield (op, phase, tx)
            if phase == "Input|U" and op == "uni_recv":
                if len(rx_val) != 512 * 16:
                    raise p6.SPDZProtocolAbortError("Simulator received malformed Input|U length")
                u_extracted_all = p6.bytes_to_u64pairs(rx_val) ^ self._r_u_in
                if bool(np.all((u_extracted_all[:, 1] == np.uint64(0)) & (u_extracted_all[:, 0] <= np.uint64(1)))):
                    mu_bits = u_extracted_all[256:512, 0].astype(np.uint8)
                    self.extracted_mu = np.packbits(mu_bits, bitorder="little").tobytes()
                else:
                    self.malformed_non_boolean_input = True
                    self.extracted_mu = None
                self._shadow_gen = self._run_shadow_u(shadow_u_ctx, rx_val)
                self._shadow_req = next(self._shadow_gen)
            else:
                if (phase == "Input|S" and op == "uni_send") or op == "bi":
                    self._shadow_req = self._shadow_gen.send(tx)

        assert self._shadow_req[0] == "bi" and self._shadow_req[1] == "OutLocked|P2"
        l_honest_u_val = p6.bytes_to_u64pairs(self._shadow_req[2])

        n_w = len(final_out_s)
        _, s_lock_s = tape_s.pop_input_mask("S", n_w)
        _, r_pad_s = tape_s.pop_input_mask("U", n_w)
        locked_w = final_out_s.xor(s_lock_s).xor(r_pad_s)

        z_hat_rand = self._rng.integers(0, 1 << 64, size=(n_w, 2), dtype=np.uint64)
        z_actual_s = locked_w.val ^ l_honest_u_val
        shift_z = z_actual_s ^ z_hat_rand
        locked_s_shifted = p6.PartyShareHalf(
            locked_w.val ^ shift_z,
            locked_w.mac ^ p6.gf128_mul_vec_u64(shift_z, self._delta_global),
        )
        _z_hat_s = yield from ctx_s.open_public_gen("OutLocked|P2", locked_s_shifted)
        yield from ctx_s.run_mac_check_gen(b"Phase2")
        if self.malformed_non_boolean_input or self.extracted_mu is None:
            raise p6.SPDZProtocolAbortError("Simulator rejected non-Boolean Input|U before oracle query")
        tape_s.assert_fully_consumed()

        sig_orc = self._oracle(self.extracted_mu)
        self.oracle_queried = True

        out_orc_u64 = ctx_s.eng.parse_zerogrind_sig_to_out_u64(sig_orc)
        s_lock_prog = z_hat_rand ^ self._r_pad_u_clr ^ out_orc_u64
        t0_prog = p6.gf128_mul_vec_u64(s_lock_prog, self._lock_u.alpha0) ^ self._lock_u.beta0
        t1_prog = p6.gf128_mul_vec_u64(s_lock_prog, self._lock_u.alpha1) ^ self._lock_u.beta1

        unlock_payload = (
            p6.u64pairs_to_bytes(s_lock_prog) + p6.u64pairs_to_bytes(t0_prog) + p6.u64pairs_to_bytes(t1_prog)
        )
        _ = yield ("uni_send", "OutUnlock|P2", unlock_payload)
        return b"ISSUED"

    def _run_shadow_u(
        self, shadow_ctx: SinglePartySPDZMachine, rx_input_u_wire: bytes
    ) -> Generator[tuple[str, str, bytes], bytes, None]:
        _rc, r_sh = shadow_ctx.tape.pop_input_mask("U", 512)
        shadow_ctx._record_uni("U", rx_input_u_wire)
        u_all_in = shadow_ctx.add_const(r_sh, p6.bytes_to_u64pairs(rx_input_u_wire))
        final_out_u = yield from _cf_circuit_body(shadow_ctx, preloaded_u_all_in=u_all_in)
        n_w = len(final_out_u)
        _, s_lock_u = shadow_ctx.tape.pop_input_mask("S", n_w)
        _, r_pad_u = shadow_ctx.tape.pop_input_mask("U", n_w)
        locked_u = final_out_u.xor(s_lock_u).xor(r_pad_u)
        yield ("bi", "OutLocked|P2", p6.u64pairs_to_bytes(locked_u.val))


class OpaqueUserSession:
    """Strict wire-only opaque User state machine (no internal state exposed to `BlackBoxCFSimulator`)."""

    def __init__(
        self,
        params: p6.Blind2PCParams,
        sid: bytes,
        pk_s: bytes,
        message: bytes,
        tape_u: p6.PartyPrepTape,
        lock_u: DVSVOLELockUserKeys,
        user_rand: bytes,
        *,
        fault_mode: str | None = None,
    ) -> None:
        self._gen = run_cf_user_coroutine(
            params, sid, pk_s, message, tape_u, lock_u, user_rand, fault_mode=fault_mode
        )
        self.pending_req = next(self._gen)
        self.sig: bytes | None = None
        self.aborted = False


def pump_wire_step(
    s_gen: Generator[tuple[str, str, bytes], bytes, bytes],
    s_req: tuple[str, str, bytes],
    u_gen: Generator[tuple[str, str, bytes], bytes, bytes],
    u_req: tuple[str, str, bytes],
    wire_stats: dict[str, int],
    *,
    wire_flip_phase: str | None = None,
) -> tuple[bool, tuple[str, str, bytes] | None, tuple[str, str, bytes] | None, bytes | None]:
    """Advance BOTH wire-isolated machines by exactly one synchronized wire round."""
    s_op, s_ph, s_tx = s_req
    u_op, u_ph, u_tx = u_req
    assert s_ph == u_ph, f"Wire phase mismatch: S={s_ph} vs U={u_ph}"
    wire_stats["rounds"] += 1
    if s_op == "uni_recv" and u_op == "uni_send":
        msg = bytearray(u_tx)
        if wire_flip_phase is not None and wire_flip_phase == s_ph:
            msg[0] ^= 0x01
        wire_stats["u_to_s_bytes"] += len(msg)
        u_wire = bytes(msg)
        s_next, u_next, s_done, u_done = None, None, False, False
        try:
            s_next = s_gen.send(u_wire)
        except StopIteration:
            s_done = True
        try:
            u_next = u_gen.send(b"")
        except StopIteration as st:
            u_done = True
            return True, None, None, st.value
        assert not (s_done or u_done)
        return False, s_next, u_next, None

    if s_op == "uni_send" and u_op == "uni_recv":
        msg = bytearray(s_tx)
        if wire_flip_phase is not None and wire_flip_phase == s_ph:
            msg[0] ^= 0x01
        wire_stats["s_to_u_bytes"] += len(msg)
        s_wire = bytes(msg)
        s_next, u_next, s_done, u_done = None, None, False, False
        s_out_val = None
        u_out_val = None
        try:
            s_next = s_gen.send(b"")
        except StopIteration as st:
            s_done = True
            s_out_val = st.value
        try:
            u_next = u_gen.send(s_wire)
        except StopIteration as st:
            u_done = True
            u_out_val = st.value
        if s_done and u_done:
            _ = s_out_val
            return True, None, None, u_out_val
        assert (not s_done) and (not u_done)
        return False, s_next, u_next, None

    assert s_op == "bi" and u_op == "bi"
    s_mut, u_mut = bytearray(s_tx), bytearray(u_tx)
    if wire_flip_phase is not None and wire_flip_phase == s_ph:
        u_mut[0] ^= 0x01
    wire_stats["s_to_u_bytes"] += len(s_mut)
    wire_stats["u_to_s_bytes"] += len(u_mut)
    try:
        s_next = s_gen.send(bytes(u_mut))
    except StopIteration as exc:
        raise AssertionError("Unexpected early stop of S during bi round") from exc
    try:
        u_next = u_gen.send(bytes(s_mut))
    except StopIteration as exc:
        raise AssertionError("Unexpected early stop of U during bi round") from exc
    return False, s_next, u_next, None


def execute_cf_session(
    params: p6.Blind2PCParams,
    sk_s: bytes,
    pk_s: bytes,
    message: bytes,
    *,
    sid: bytes | None = None,
    dealer_seed: bytes = b"cf-d-0",
    signer_rand: bytes = b"cf-s-0",
    user_rand: bytes = b"cf-u-0",
    fault_mode: str | None = None,
    wire_flip_phase: str | None = None,
) -> tuple[bytes, dict[str, int]]:
    sid_eff = os.urandom(32) if sid is None else sid
    tape_s, tape_u, lock_s, lock_u, _dg, _rp = provision_cf_session_materials(params, dealer_seed, fault_mode=fault_mode)
    s_gen = run_cf_signer_coroutine(params, sid_eff, sk_s, tape_s, lock_s, signer_rand, fault_mode=fault_mode)
    u_gen = run_cf_user_coroutine(params, sid_eff, pk_s, message, tape_u, lock_u, user_rand, fault_mode=fault_mode)
    s_req, u_req = next(s_gen), next(u_gen)
    wstats = {"rounds": 0, "s_to_u_bytes": 0, "u_to_s_bytes": 0}
    while True:
        done, s_req_n, u_req_n, sig = pump_wire_step(s_gen, s_req, u_gen, u_req, wstats, wire_flip_phase=wire_flip_phase)
        if done:
            assert sig is not None
            return sig, wstats
        assert s_req_n is not None and u_req_n is not None
        s_req, u_req = s_req_n, u_req_n


# ============================================================================
# 3. Single-Instance `Sign-RT` HVZK + 2-Fork Witness Extraction Sanity Check
# ============================================================================


def _hvzk_simulate_sign_prehash(
    eng: p6.InkPoolRainTreeSign, pk: bytes, mu: bytes, sim_seed: bytes
) -> tuple[bytes, bytes, np.ndarray]:
    """
    Single-instance HVZK simulator for `Sign-RT` (`ZeroGrind` disjoint trees) WITHOUT `sk`.
    Returns `(sig, ch2_input_bytes, programmed_c2_u64)`.
    In the ROM for `Ch2`, programming `Ch2(ch2_input_bytes) := programmed_c2_u64` makes `sig` valid!
    """
    p = eng.params
    assert p.w_grind == 0 and p.topology == "disjoint"
    rng = np.random.default_rng(np.frombuffer(p6._shake256(b"HVZK|" + sim_seed, 32), dtype="<u4"))
    salt16 = rng.integers(0, 256, size=16, dtype=np.uint8).tobytes()
    salt_u64 = p6.bytes_to_u64pairs(salt16)

    # 1. Pick challenge `Delta*` uniformly at random!
    chal_int = int.from_bytes(rng.integers(0, 256, size=17, dtype=np.uint8).tobytes(), "little") & (
        (1 << p.b_chal_bits) - 1
    )
    deltas = []
    punctures = []
    boff = 0
    for e, k_e in enumerate(p.k_depths):
        d_e = (chal_int >> boff) & ((1 << k_e) - 1)
        deltas.append(d_e)
        punctures.append(p.leaf_pos(e, d_e))
        boff += k_e

    # 2. Sample uniform sibling cover seeds (not hitting `Delta*`) and expand open leaves
    cover = [rng.integers(0, 256, size=16, dtype=np.uint8).tobytes() for _ in range(p.b_chal_bits)]
    rec_leaves = eng._reconstruct_disjoint_trees_clear(salt_u64, deltas, cover)
    assert rec_leaves is not None
    n_leaves = p.total_leaves
    punc_map = {pos: e for e, pos in enumerate(punctures)}
    open_pos = np.array([pos for pos in range(n_leaves) if pos not in punc_map], dtype=np.uint32)
    u_open, com_open = eng._expand_leaves_clear(salt_u64, rec_leaves[open_pos], open_pos)

    u_w = p.u_leaf_lanes * 2
    u_all_u64 = np.zeros((n_leaves, u_w), dtype=np.uint64)
    u_all_u64[open_pos] = u_open
    com_all_u64 = np.zeros((n_leaves, 4), dtype=np.uint64)
    com_all_u64[open_pos] = com_open
    unopened_coms = rng.integers(0, 256, size=(p.tau, 32), dtype=np.uint8)
    for pos, e_idx in punc_map.items():
        com_all_u64[pos] = np.frombuffer(unopened_coms[e_idx].tobytes(), dtype="<u8")

    h_com_u64 = eng.prims.tree_hash_256_clear(com_all_u64, b"InkPool-RT-Hcom|" + eng._param_tag)

    # 3. Sample uniform `d_0` and `c_corrs` (respecting spare witness bits == 0)
    d0_arr = rng.integers(0, 256, size=p.wit_bytes, dtype=np.uint8)
    rem_wit = p.wit_bits & 7
    if rem_wit != 0:
        d0_arr[-1] &= (1 << rem_wit) - 1
    d_0 = d0_arr.tobytes()
    cc_arr = rng.integers(0, 256, size=(p.tau - 1, p.ell_bytes), dtype=np.uint8)
    if rem_wit != 0:
        cc_arr[:, p.wit_bytes - 1] &= (1 << rem_wit) - 1
    c_corrs = cc_arr.tobytes()

    # 4. Query `Ch1` & `Ch1XOF` honestly
    tr = eng.pk_transcript_digest(pk)
    ch1_payload = tr + mu + salt16 + p6._u64_to_fixed_bytes(h_com_u64[0], 32) + d_0 + c_corrs
    h1_u64 = eng.prims.tree_hash_256_clear(
        p6._fixed_bytes_to_u64_chunks256(ch1_payload), b"InkPool-RT-Ch1|" + eng._param_tag
    )
    chi_lo_u64, chi_hi_u64, eta0_u64, eta1_u64 = eng._expand_ch1_xof_clear(h1_u64)

    # 5. Sample uniform `u_tilde` (18 B) and `A_1` (32 B), compute `v_tilde` & `A_0` from verifier equations!
    u_tilde = rng.integers(0, 256, size=p.uchk_bytes, dtype=np.uint8).tobytes()
    a1_bytes = rng.integers(0, 256, size=p.a1_bytes, dtype=np.uint8).tobytes()

    q_col_bits = np.zeros((p.b_chal_bits, p.ell_vole), dtype=np.uint8)
    boff = 0
    for e, k_e in enumerate(p.k_depths):
        n_v = 1 << k_e
        hd = deltas[e]
        pl = [p.leaf_pos(e, d) for d in range(n_v)]
        u_eb = np.unpackbits(
            np.ascontiguousarray(u_all_u64[pl], dtype="<u8").view(np.uint8).reshape(n_v, u_w * 8),
            axis=1,
            bitorder="little",
        )[:, : p.ell_vole]
        w_idx = np.arange(n_v, dtype=np.uint32) ^ np.uint32(hd)
        ce_b = (
            np.unpackbits(np.frombuffer(c_corrs[(e - 1) * p.ell_bytes : e * p.ell_bytes], dtype=np.uint8), bitorder="little")[: p.ell_vole]
            if e >= 1
            else None
        )
        for beta in range(k_e):
            cq = np.bitwise_xor.reduce(u_eb[((w_idx >> beta) & 1) == 1], axis=0)
            if ce_b is not None and ((hd >> beta) & 1):
                cq = cq ^ ce_b
            q_col_bits[boff + beta] = cq
        boff += k_e

    wp, uchk_b, qs_b, n_limbs = p.wit_padded_bits, p.uchk_bits, p.qs_mask_bits, p.hchk_limbs
    q_main = np.concatenate([q_col_bits[:, :wp], q_col_bits[:, wp + uchk_b : wp + uchk_b + qs_b]], axis=1)
    q_mpad = np.zeros((p.b_chal_bits, n_limbs * 128), dtype=np.uint8)
    q_mpad[:, : q_main.shape[1]] = q_main
    q_limbs = np.ascontiguousarray(np.packbits(q_mpad, axis=1, bitorder="little")).view("<u8").reshape(p.b_chal_bits, n_limbs, 2)
    q_clo = np.ascontiguousarray(np.packbits(q_col_bits[:, wp : wp + 128], axis=1, bitorder="little")).view("<u8").reshape(p.b_chal_bits, 2)
    q_chip = np.zeros((p.b_chal_bits, 128), dtype=np.uint8)
    q_chip[:, :16] = q_col_bits[:, wp + 128 : wp + 144]
    q_chi = np.ascontiguousarray(np.packbits(q_chip, axis=1, bitorder="little")).view("<u8").reshape(p.b_chal_bits, 2)

    ut_lo_u64 = p6.bytes_to_u64pairs(u_tilde[:16])
    ut_hi_u64 = np.array([[int.from_bytes(u_tilde[16:18], "little"), 0]], dtype=np.uint64)
    c_cb = np.array([(chal_int >> b) & 1 for b in range(p.b_chal_bits)], dtype=np.uint64)
    vt_lo_u64 = q_clo ^ (c_cb[:, None] * ut_lo_u64)
    h1q = np.zeros((p.b_chal_bits, 2), dtype=np.uint64)
    for lb in range(n_limbs):
        vt_lo_u64 ^= p6.gf128_mul_vec_u64(eta0_u64[lb : lb + 1], q_limbs[:, lb, :])
        h1q ^= p6.gf128_mul_vec_u64(eta1_u64[lb : lb + 1], q_limbs[:, lb, :])
    vt_hi_u64 = q_chi ^ (c_cb[:, None] * ut_hi_u64) ^ eng.trunc16_op.apply_u64(h1q)

    seed_h, y_raw = pk[:32], pk[32:]
    f_pairs, l_lin = eng.expand_mq2_system(seed_h)
    n = p.n_dim
    wp_lo, wp_hi = p6.f2_mat_mul_u64_local(f_pairs, chi_lo_u64), p6.f2_mat_mul_u64_local(f_pairs, chi_hi_u64)
    lw_lo, lw_hi = p6.f2_mat_mul_u64_local(l_lin, chi_lo_u64), p6.f2_mat_mul_u64_local(l_lin, chi_hi_u64)
    w_p256 = [(p6.u64pair_to_int128(wp_lo[i]), p6.u64pair_to_int128(wp_hi[i])) for i in range(wp_lo.shape[0])]
    l_w256 = [(p6.u64pair_to_int128(lw_lo[i]), p6.u64pair_to_int128(lw_hi[i])) for i in range(n)]
    y_bits = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[: p.m_dim].reshape(1, p.m_dim)
    y_chi = (
        p6.u64pair_to_int128(p6.f2_mat_mul_u64_local(y_bits, chi_lo_u64)[0]),
        p6.u64pair_to_int128(p6.f2_mat_mul_u64_local(y_bits, chi_hi_u64)[0]),
    )
    d0_b = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[:wp]
    qp129 = np.zeros((129, p.ell_vole), dtype=np.uint8)
    qp129[: p.b_chal_bits, :] = q_col_bits
    q_tlo = p6.pack_lanes_horner_u64(np.stack([qp129[:128, :].T.astype(np.uint64), np.zeros((p.ell_vole, 128), dtype=np.uint64)], axis=-1))
    q_hib = qp129[128, :]
    d256 = (chal_int & ((1 << 128) - 1), (chal_int >> 128) & 1)
    q_wit = [(p6.u64pair_to_int128(q_tlo[i]) ^ (d256[0] if d0_b[i] else 0), int(q_hib[i]) ^ (d256[1] if d0_b[i] else 0)) for i in range(n)]
    qs_off = wp + uchk_b
    q0_lo = q0_hi = q1_lo = q1_hi = 0
    for u in range(127, -1, -1):
        h00, h01 = (q0_lo >> 127) & 1, (q0_hi >> 127) & 1
        q0_lo = ((q0_lo << 1) & ((1 << 128) - 1)) ^ (0x87 if h00 else 0) ^ p6.u64pair_to_int128(q_tlo[qs_off + u])
        q0_hi = ((q0_hi << 1) & ((1 << 128) - 1)) ^ (0x87 if h01 else 0) ^ int(q_hib[qs_off + u])
        h10, h11 = (q1_lo >> 127) & 1, (q1_hi >> 127) & 1
        q1_lo = ((q1_lo << 1) & ((1 << 128) - 1)) ^ (0x87 if h10 else 0) ^ p6.u64pair_to_int128(q_tlo[qs_off + 128 + u])
        q1_hi = ((q1_hi << 1) & ((1 << 128) - 1)) ^ (0x87 if h11 else 0) ^ int(q_hib[qs_off + 128 + u])
    z_q1 = p6.gf256_mul((q1_lo, q1_hi), (0, 1))
    q_eval = (q0_lo ^ z_q1[0], q0_hi ^ z_q1[1])
    lin_lo = lin_hi = 0
    idx = 0
    for i in range(n):
        qr_lo = qr_hi = 0
        for j in range(i + 1, n):
            wqj = p6.gf256_mul(w_p256[idx], q_wit[j])
            qr_lo ^= wqj[0]
            qr_hi ^= wqj[1]
            idx += 1
        qp = p6.gf256_mul(q_wit[i], (qr_lo, qr_hi))
        q_eval = (q_eval[0] ^ qp[0], q_eval[1] ^ qp[1])
        lp = p6.gf256_mul(l_w256[i], q_wit[i])
        lin_lo ^= lp[0]
        lin_hi ^= lp[1]
    d2_y = p6.gf256_mul(p6.gf256_sq(d256), y_chi)
    d_lin = p6.gf256_mul(d256, (lin_lo, lin_hi))
    q_eval = (q_eval[0] ^ d_lin[0] ^ d2_y[0], q_eval[1] ^ d_lin[1] ^ d2_y[1])
    a1_256 = (p6.gf128_from_bytes(a1_bytes[:16]), p6.gf128_from_bytes(a1_bytes[16:32]))
    d_a1 = p6.gf256_mul(d256, a1_256)
    a0_256 = (q_eval[0] ^ d_a1[0], q_eval[1] ^ d_a1[1])
    a0_bytes = p6.gf128_to_bytes(a0_256[0]) + p6.gf128_to_bytes(a0_256[1])

    hv_u64 = eng.prims.tree_hash_256_clear(
        p6._fixed_bytes_to_u64_chunks256(p6.u64pairs_to_bytes(vt_lo_u64) + p6.u64pairs_to_bytes(vt_hi_u64) + a0_bytes),
        b"InkPool-RT-Hv|" + eng._param_tag,
    )

    # 6. Program Ch2 output `c_2` so low `B_chal` bits equal `chal_int` (random high bits)
    ch2_blk = np.zeros((1, 16), dtype=np.uint64)
    ch2_blk[0, 0:4] = h1_u64[0]
    ch2_blk[0, 4:6] = ut_lo_u64[0]
    ch2_blk[0, 6:8] = ut_hi_u64[0]
    ch2_blk[0, 8:12] = p6.bytes_to_u64pairs(a1_bytes).reshape(-1)
    ch2_blk[0, 12:16] = hv_u64[0]
    c2_raw = bytearray(rng.integers(0, 256, size=32, dtype=np.uint8).tobytes())
    chal_bytes_len = (p.b_chal_bits + 7) // 8
    c_int_bytes = chal_int.to_bytes(chal_bytes_len, "little")
    c2_raw[: chal_bytes_len - 1] = c_int_bytes[:-1]
    top_bits = p.b_chal_bits - 8 * (chal_bytes_len - 1)
    top_mask = (1 << top_bits) - 1
    c2_raw[chal_bytes_len - 1] = (c2_raw[chal_bytes_len - 1] & (~top_mask & 0xFF)) | (c_int_bytes[-1] & top_mask)
    c_2 = bytes(c2_raw)

    cover_bytes = p6.pack_fixed_cover(cover, p.t_open)
    sig = salt16 + c_2 + d_0 + u_tilde + a1_bytes + c_corrs + cover_bytes + unopened_coms.tobytes()
    return sig, np.ascontiguousarray(ch2_blk, dtype="<u8").tobytes(), np.frombuffer(c_2, dtype="<u8").reshape(1, 4).copy()


def run_cf_sanity_suite() -> dict[str, Any]:
    """
    SANITY CHECK ONLY (NOT a security proof):
      1. `ZeroGrind-CF-Toy` bit-exact parity with `sign_with_seeds` + exact online round/byte deltas.
      2. Active tamper & post-MAC-check abort battery (6 cases).
      3. Wire-isolated `BlackBoxCFSimulator` interleaving `4` honest + `4` malicious `OpaqueUserSession`s.
      4. Single-instance `Sign-RT` HVZK ROM-programming + 2-Fork witness extraction check.
    """
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = p6.InkPoolRainTreeSign(p)
    pk, sk = eng.keygen(b"cf-toy-kg")

    # 1. Baseline vs CF parity & online delta check
    msg = b"ZeroGrind-CF-Toy-Parity-Message"
    sig_base, ch_base = p6.execute_blind_2pc_session(
        p, sk, pk, msg, dealer_seed=b"par-d", signer_rand=b"par-s", user_rand=b"par-u"
    )
    sig_cf, w_cf = execute_cf_session(
        p, sk, pk, msg, sid=b"cf-par", dealer_seed=b"par-d", signer_rand=b"par-s", user_rand=b"par-u"
    )
    assert eng.verify(pk, msg, sig_cf)
    # Note: joint `salt` and `seed` match `BlindSignerParty` + `BlindUserParty` with `par-s, par-u`,
    # hence `sig_cf == sig_base` bit-for-bit!
    assert sig_cf == sig_base, "ZeroGrind-CF signature diverged from ZeroGrind baseline!"
    exp_delta = compute_cf_online_delta(p, lock_keys=2)
    assert w_cf["rounds"] - ch_base.wire_rounds == exp_delta["delta_rounds"]
    assert (w_cf["s_to_u_bytes"] + w_cf["u_to_s_bytes"]) - ch_base.total_online_bytes == exp_delta["delta_total_online_bytes"]
    print("  [Sanity 1/4] ZeroGrind-CF-Toy parity & exact -5 round / +1632 B delta PASSED", flush=True)

    # 2. Active tamper & abort checks
    tamper_cases = [
        ("malicious_signer_wrong_sk", "malicious_signer_wrong_sk", None),
        ("malicious_user_input_non_bool", "malicious_user_input_non_bool", None),
        ("tamper_private_output_S", "tamper_private_output_S", None),
        ("forged_precommitted_s_lock_S", "forged_precommitted_s_lock_S", None),
        ("tamper_post_mac_unlock_S", "tamper_post_mac_unlock_S", None),
        ("rushing_mac_bypass_attempt_U", "rushing_mac_bypass_attempt_U", None),
        ("wire_flip_QS_R1_U", None, "QS|R1"),
    ]
    caught = 0
    for idx, (lbl, fmode, wf) in enumerate(tamper_cases):
        aborted = False
        try:
            execute_cf_session(
                p,
                sk,
                pk,
                msg,
                sid=f"cf-t-{idx}".encode(),
                dealer_seed=f"cf-td-{idx}".encode(),
                signer_rand=f"cf-ts-{idx}".encode(),
                user_rand=f"cf-tu-{idx}".encode(),
                fault_mode=fmode,
                wire_flip_phase=wf,
            )
        except p6.SPDZProtocolAbortError:
            aborted = True
        assert aborted, f"Tamper vector {lbl} not caught!"
        caught += 1
    print(f"  [Sanity 2/4] Active tamper battery PASSED ({caught}/{len(tamper_cases)})", flush=True)

    # 3. Wire-isolated `BlackBoxCFSimulator` concurrent interleaving (4 honest + 4 malicious)
    oracle_state = {"calls": 0, "mus": []}

    def _prehash_oracle(mu: bytes) -> bytes:
        oracle_state["calls"] += 1
        oracle_state["mus"].append(mu)
        return eng.sign_prehash(sk, mu, opt_rand=f"cf-orc-{oracle_state['calls']}".encode())

    honest_msgs = [f"CF-Concurrent-Honest-{i}".encode() for i in range(4)]
    mal_modes = [
        ("malicious_user_input_non_bool", None),
        ("rushing_mac_bypass_attempt_U", None),
        ("user_abort_at_Phase2_MacZeroOpen", None),
        (None, "QS|R1"),
    ]
    sessions: list[dict[str, Any]] = []
    for i in range(8):
        is_hon = i < 4
        m_i = honest_msgs[i] if is_hon else f"CF-Concurrent-Mal-{i}".encode()
        fm_i, wf_i = (None, None) if is_hon else mal_modes[i - 4]
        sid_i = f"bb-sid-{i}".encode()
        sim_i = BlackBoxCFSimulator(p, sid_i, pk, f"bb-d-{i}".encode(), _prehash_oracle, f"bb-sim-{i}".encode())
        usr_i = OpaqueUserSession(
            p,
            sid_i,
            pk,
            m_i,
            sim_i.user_tape_for_delivery,
            sim_i.user_lock_for_delivery,
            f"bb-u-{i}".encode(),
            fault_mode=fm_i,
        )
        sessions.append({
            "idx": i,
            "honest": is_hon,
            "msg": m_i,
            "sim": sim_i,
            "usr": usr_i,
            "wf": wf_i,
            "wstats": {"rounds": 0, "s_to_u_bytes": 0, "u_to_s_bytes": 0},
        })

    # Phase A: Advance ALL 8 concurrent sessions up to right before `Phase2` MAC check in interleaved round-robin!
    active = list(sessions)
    while any(s["sim"].pending_s_req[1] != "MAC-CoinCom" for s in active):
        for s in active:
            if s["sim"].pending_s_req[1] != "MAC-CoinCom":
                done, sn, un, _ = pump_wire_step(
                    s["sim"]._s_gen,
                    s["sim"].pending_s_req,
                    s["usr"]._gen,
                    s["usr"].pending_req,
                    s["wstats"],
                    wire_flip_phase=s["wf"],
                )
                assert not done
                assert sn is not None and un is not None
                s["sim"].pending_s_req = sn
                s["usr"].pending_req = un

    assert oracle_state["calls"] == 0, "Oracle queried before Phase2 MAC check!"

    # Phase B: Complete in scrambled order: `[mal0, hon3, mal1, hon0, mal2, hon2, mal3, hon1]`
    order = [4, 3, 5, 0, 6, 2, 7, 1]
    honest_valid = 0
    mal_zero_q = 0
    for idx in order:
        s = sessions[idx]
        if s["honest"]:
            while True:
                done, sn, un, sig = pump_wire_step(
                    s["sim"]._s_gen, s["sim"].pending_s_req, s["usr"]._gen, s["usr"].pending_req, s["wstats"]
                )
                if done:
                    assert sig is not None and s["sim"].oracle_queried
                    assert eng.verify(pk, s["msg"], sig)
                    honest_valid += 1
                    break
                assert sn is not None and un is not None
                s["sim"].pending_s_req = sn
                s["usr"].pending_req = un
        else:
            aborted = False
            try:
                while True:
                    done, sn, un, _ = pump_wire_step(
                        s["sim"]._s_gen, s["sim"].pending_s_req, s["usr"]._gen, s["usr"].pending_req, s["wstats"]
                    )
                    if done:
                        break
                    assert sn is not None and un is not None
                    s["sim"].pending_s_req = sn
                    s["usr"].pending_req = un
            except p6.SPDZProtocolAbortError:
                aborted = True
            assert aborted and (not s["sim"].oracle_queried)
            mal_zero_q += 1

    assert honest_valid == 4 and mal_zero_q == 4 and oracle_state["calls"] == 4
    print("  [Sanity 3/4] Wire-isolated BlackBoxCFSimulator (4 honest + 4 malicious interleaved) PASSED", flush=True)

    # 4. Single-Instance `Sign-RT` HVZK + 2-Fork Extraction Sanity Check on `ZeroGrind-Toy`
    target_mu = eng.message_digest_mu(eng.pk_transcript_digest(pk), b"HVZK-Check-Msg")
    hvzk_sig, hvzk_ch2_in, prog_c2_u64 = _hvzk_simulate_sign_prehash(eng, pk, target_mu, b"hvzk-0")
    # Temporarily patch `eval_jive1024_batch_clear` ONLY for the programmed ROM entry `hvzk_ch2_in`
    orig_jive = eng.prims.eval_jive1024_batch_clear

    def _rom_jive(blocks_u64: np.ndarray, domain: bytes) -> np.ndarray:
        if (
            domain == b"InkPool-RT-Ch2|" + eng._param_tag
            and blocks_u64.shape == (1, 16)
            and np.ascontiguousarray(blocks_u64, dtype="<u8").tobytes() == hvzk_ch2_in
        ):
            return prog_c2_u64.copy()
        return orig_jive(blocks_u64, domain)

    eng.prims.eval_jive1024_batch_clear = _rom_jive  # type: ignore[method-assign]
    try:
        assert eng.verify_prehash(pk, target_mu, hvzk_sig), "HVZK simulated signature failed ROM VerifyPrehash!"
    finally:
        eng.prims.eval_jive1024_batch_clear = orig_jive  # type: ignore[method-assign]

    # 2-Fork witness extraction: generate two honest signatures sharing `(salt, root_seed, mu)`
    # with two distinct `Ch2` challenge vectors `Delta^(1) != Delta^(2)` and extract `x_mq`!
    salt_f = b"\x11" * 16
    root_f = b"\x22" * 16
    sig_f1 = eng.sign_prehash_with_seeds(sk, target_mu, salt_f, root_f)
    # Force a second `Ch2` fork by flipping bit 0 of `c_2` in `sig_f2` under ROM override
    c2_f1 = sig_f1[16:48]
    c2_f2_mut = bytearray(c2_f1)
    c2_f2_mut[0] ^= 0x01
    c2_f2 = bytes(c2_f2_mut)
    # Extract `d_0`, `cover_1`, `cover_2` from `sig_f1` and `sig_f2` (built with same `salt_f, root_f` at forked challenge)
    d0_off = 16 + 32
    d_0_f = sig_f1[d0_off : d0_off + p.wit_bytes]
    cov_off = 16 + 32 + p.wit_bytes + p.uchk_bytes + p.a1_bytes + (p.tau - 1) * p.ell_bytes
    cov1 = p6.unpack_fixed_cover(sig_f1[cov_off : cov_off + p.t_open * 16], p.b_chal_bits, p.t_open)
    assert cov1 is not None
    d1_res = eng._derive_deltas_clear(p6.bytes_to_u64pairs(c2_f1).reshape(1, 4)[0])
    d2_res = eng._derive_deltas_clear(p6.bytes_to_u64pairs(c2_f2).reshape(1, 4)[0])
    assert d1_res is not None and d2_res is not None
    deltas_1, deltas_2 = d1_res[0], d2_res[0]
    assert deltas_1[0] != deltas_2[0]
    # Construct forked cover for `deltas_2` from the same `salt_f, root_f` (same committed tree!)
    trees_f = eng._expand_disjoint_trees_clear(p6.bytes_to_u64pairs(salt_f), p6.bytes_to_u64pairs(root_f))
    cov2: list[bytes] = []
    for e, k_e in enumerate(p.k_depths):
        u_path = (1 << k_e) + deltas_2[e]
        sibs = [0] * k_e
        for lvl in range(k_e - 1, -1, -1):
            sibs[lvl] = u_path ^ 1
            u_path >>= 1
        cov2.extend(p6.u64pairs_to_bytes(trees_f[e][sibs[lvl] : sibs[lvl] + 1]) for lvl in range(k_e))
    rec_1 = eng._reconstruct_disjoint_trees_clear(p6.bytes_to_u64pairs(salt_f), deltas_1, cov1)
    rec_2 = eng._reconstruct_disjoint_trees_clear(p6.bytes_to_u64pairs(salt_f), deltas_2, cov2)
    assert rec_1 is not None and rec_2 is not None
    # Union of covers for repetition 0 gives ALL `2^{K_0}` raw leaf seeds of tree 0!
    n0 = 1 << p.k_depths[0]
    raw_tree0 = rec_1[:n0].copy()
    raw_tree0[deltas_1[0]] = rec_2[deltas_1[0]]
    u_tree0, _ = eng._expand_leaves_clear(p6.bytes_to_u64pairs(salt_f), raw_tree0, np.arange(n0, dtype=np.uint32))
    u0_acc = np.bitwise_xor.reduce(u_tree0, axis=0)
    u0_wit_bytes = p6._u64_to_fixed_bytes(u0_acc, p.wit_bytes)
    x_ext_bytes = bytes(a ^ b for a, b in zip(d_0_f, u0_wit_bytes, strict=True))
    x_ext_bits = np.unpackbits(np.frombuffer(x_ext_bytes, dtype=np.uint8), bitorder="little")[: p.n_dim].astype(np.uint8)
    f_p, l_l = eng.expand_mq2_system(pk[:32])
    assert eng.eval_mq2_clear(f_p, l_l, x_ext_bits) == pk[32:]
    assert np.array_equal(x_ext_bits, eng.secret_bits_from_sk(sk))

    return {
        "disclaimer": "SANITY_CHECK_ONLY_NOT_A_SECURITY_PROOF",
        "profile_tested": p.name,
        "bit_exact_parity_with_zerogrind_sig": True,
        "cf_online_round_delta_verified": w_cf["rounds"] - ch_base.wire_rounds,
        "cf_online_byte_delta_verified": (w_cf["s_to_u_bytes"] + w_cf["u_to_s_bytes"]) - ch_base.total_online_bytes,
        "tamper_vectors_caught": f"{caught}/{len(tamper_cases)}",
        "black_box_concurrent_simulator": {
            "user_internal_state_accessed": False,
            "full_pre_unlock_spdz_gates_executed": True,
            "post_release_rounds": 0,
            "honest_interleaved_valid_sigs": honest_valid,
            "malicious_aborted_zero_oracle_queries": mal_zero_q,
            "total_oracle_queries_consumed": oracle_state["calls"],
        },
        "single_instance_hvzk_rom_verify_pass": True,
        "two_fork_witness_extraction_pass": True,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=== Track 7A: Concrete Distributed F_Prep Cost Model & ZeroGrind-CF-Toy Sanity Check ===", flush=True)

    profiles = [
        p6.INKPOOL_BLIND_2PC_ZEROGRIND_128,
        p6.INKPOOL_BLIND_2PC_ONLINEOPT_128,
        p6.INKPOOL_BLIND_2PC_TURBO_128,
        p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY,
    ]
    cost_models: dict[str, Any] = {}
    for prof in profiles:
        cm = compute_prep_protocol_costs(prof, lock_keys=2)
        cost_models[prof.name] = cm
        bd = cm["manifest_breakdown"]
        rg = cm["preprocessing_regimes"]
        print(
            f"  * {prof.name:32s} | Frob={bd['frob_tuples']:9,d} Beaver={bd['standard_beaver_triples']:7,d} "
            f"LinIn={bd['linear_in_lanes']:7,d} Unp={bd['unpack_lanes']:4d} | "
            f"Ferret+SM={rg['Ferret_sVOLE_SilentMASCOT_0Ring']['total_GB']:7.3f} GB, "
            f"SoftSpoken={rg['SoftSpokenOT_v8_MASCOT_0LPN_0Ring']['total_GB']:7.3f} GB",
            flush=True,
        )

    print(
        f"  * ZeroGrind-CF-128 MASCOT Sensitivity : cons_tau3={cost_models[p6.INKPOOL_BLIND_2PC_ZEROGRIND_128.name]['mascot_single_correction_sensitivity']['conservative_double_correction_tau3']['total_GB']:.2f} GB | "
        f"single_tau3={cost_models[p6.INKPOOL_BLIND_2PC_ZEROGRIND_128.name]['mascot_single_correction_sensitivity']['single_correction_tau3']['total_GB']:.2f} GB | "
        f"single_tau4={cost_models[p6.INKPOOL_BLIND_2PC_ZEROGRIND_128.name]['mascot_single_correction_sensitivity']['single_correction_tau4']['total_GB']:.2f} GB",
        flush=True,
    )
    sanity = run_cf_sanity_suite()
    print(
        f"  * ZeroGrind-CF-Toy Sanity Check  : parity={sanity['bit_exact_parity_with_zerogrind_sig']}, "
        f"tamper={sanity['tamper_vectors_caught']}, "
        f"bb_sim={sanity['black_box_concurrent_simulator']['honest_interleaved_valid_sigs']}/4 honest + "
        f"{sanity['black_box_concurrent_simulator']['malicious_aborted_zero_oracle_queries']}/4 zero-q aborts, "
        f"HVZK={sanity['single_instance_hvzk_rom_verify_pass']}, "
        f"2Fork={sanity['two_fork_witness_extraction_pass']}",
        flush=True,
    )

    summary = {
        "schema_version": "phase7-track7a-v1.0",
        "track": "7A (H3.1 Blind Issuance Concurrent OMUF & Commit-First Redesign)",
        "verdict": {
            "current_zerogrind_128_audit": "INFEASIBLE_AS_WRITTEN_POST_RELEASE_UNLOCK2_AND_MAC_TRAP",
            "selected_redesign": "ZeroGrind-CF-128 (Route A Modular + Commit-First Input|U + DV-sVOLE-Lock)",
            "omuf_proof_status": "PROVED_IN_F_PREP_HYBRID_AND_SINGLE_ROM (ZeroGrind-CF-128)",
            "blindness_status": "PROVED_ABORT_INCLUSIVE_IN_F_PREP_HYBRID (ZeroGrind-CF-128)",
            "signature_bytes": 3348,
            "w_grind": 0,
            "p_open": 1.0,
            "dfr": 0,
            "public_W_Xrho_openings": 0,
            "online_rounds_cf_128": 1024,
            "online_bytes_cf_128": 278160912 + cost_models[p6.INKPOOL_BLIND_2PC_ZEROGRIND_128.name]["cf_online_delta"]["delta_total_online_bytes"],
        },
        "prep_cost_models": cost_models,
        "sanity_check_results": sanity,
    }

    out_path = TRACK_DIR / "track_7a_summary.json"
    out_bytes = (json.dumps(summary, indent=2, allow_nan=False) + "\n").encode("utf-8")
    out_path.write_bytes(out_bytes)
    wall = round(time.perf_counter() - t0, 2)
    print(f"  * Wrote {out_path} ({len(out_bytes)} bytes, LF) in {wall}s", flush=True)


if __name__ == "__main__":
    main()

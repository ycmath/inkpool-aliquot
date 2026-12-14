#!/usr/bin/env python3
"""
Phase 8 Breakthrough #3a — `ZeroGrind-CF-H1`: Shallow 26-Tree Commit-First Blind 2PC
====================================================================================

Keeps the full 129-bit zero-grind challenge (`0` grinding, `0` new cryptographic primitives,
`0` rings, `0` lattices, `0` trapdoors, `p_open = 1.0`, `DFR = 0`, exact Commit-First + 256-bit
`DV-sVOLE-Lock`) while redistributing the 129 challenge bits from `12` deep trees
`K = [11^9, 10^3]` (`L = 21,504`) across `tau = 26` shallow disjoint trees:

    K = [5^{25}, 4^1],   sum(K) = 129,   L = 25 * 32 + 16 = 816 leaves.

Exact verified reductions vs `ZeroGrind-CF-128`:
  - `N_Rain`: `7,662` (`9*L - tau + 344`), `J_Hcom`: `273` (`J_total = 340`)
  - Total `GF(2^128)` multiplications: `389,734` (`19.84x` drop vs `7,732,530`)
  - Offline preprocessing (Ferret+Silent-MASCOT): `9.68 GB` conservative / `6.49 GB` (`~6.4 GB`)
    single-correction `tau_MASCOT = 4` / `4.89 GB` single-correction `tau_MASCOT = 3`
  - Online communication: `16.07 MB` across `721` rounds (`4,790 B` stateless `Sign-RT` sig)
"""

from __future__ import annotations

import argparse
import gc
import hmac
import math
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = THIS_DIR.parents[1]
H31_DIR = WORKSPACE_ROOT / "phase6_frontier" / "h3_1_blind_2pc"
T7A_DIR = WORKSPACE_ROOT / "phase7_breakthrough" / "track_7a_blind_omuf"
for _p in (str(H31_DIR), str(T7A_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import blind_2pc_cf_proto as cf  # noqa: E402
import blind_2pc_proto as p6  # noqa: E402
import prep_cost_model as pcm  # noqa: E402

ZEROGRIND_CF_H1_NAME = "InkPool-Blind-2PC-ZeroGrind-CF-H1"

INKPOOL_BLIND_2PC_ZEROGRIND_H1 = p6.Blind2PCParams(
    name="InkPool-Blind-2PC-ZeroGrind-H1",
    topology="disjoint",
    m_dim=168,
    n_dim=168,
    k_depths=(5,) * 25 + (4,),
    t_open=129,
    w_grind=0,
)


def _jive_tree_compressions(cur_lanes: int) -> int:
    """Count exact 4-to-1 `RainJive-1024` block calls in a `tree_hash_256` Merkle tree on `cur_lanes` 128-bit lanes."""
    total = 0
    lvl = 0
    while cur_lanes > 2 or lvl == 0:
        m_cnt = cur_lanes // 2
        groups = (m_cnt + 3) // 4
        total += groups
        cur_lanes = groups * 2
        lvl += 1
        if cur_lanes == 2:
            break
    return total


def count_h1_circuit_metrics(params: p6.Blind2PCParams = INKPOOL_BLIND_2PC_ZEROGRIND_H1) -> dict[str, Any]:
    """
    Independently verify exact Rain-128, RainJive-1024, S-box, Frobenius, Beaver triple,
    Stage-1/Stage-2 soundness, and distributed OT/`sVOLE` preprocessing counts for `ZeroGrind-CF-H1`.
    """
    assert params.tau == 26
    assert params.k_depths == (5,) * 25 + (4,)
    assert params.b_chal_bits == 129
    assert params.total_leaves == 816
    assert params.t_open == 129
    assert params.w_grind == 0
    assert params.sig_bytes == 4790

    # Exact closed-form & manifest-extracted counts
    n_rain_formula = 9 * params.total_leaves - params.tau + 344
    # Direct manifest decomposition (excluding RainJive nyberg chains)
    j_hcom = _jive_tree_compressions(2 * params.total_leaves)
    ch1_bits = 256 + 256 + 128 + 256 + params.wit_padded_bits + (params.tau - 1) * params.ell_vole
    ch1_bits += (-ch1_bits) % 256
    j_ch1 = _jive_tree_compressions(ch1_bits // 128)
    j_hv = _jive_tree_compressions(2 * params.b_chal_bits + 2)
    j_ch2 = 1
    j_total = j_hcom + j_ch1 + j_hv + j_ch2

    # Direct Rain-128 block count from tree schedule + leaf expansion + Ch1XOF:
    tree_nodes = params.tau + sum(
        sum(2 * (1 << lvl) for k_e in params.k_depths if lvl < k_e) for lvl in range(params.k_hi)
    )
    leaf_evals = params.total_leaves * params.total_leaf_lanes
    ch1xof_evals = 2 * params.m_dim + 2 * params.hchk_limbs
    n_rain_direct = tree_nodes + leaf_evals + ch1xof_evals
    assert n_rain_direct == n_rain_formula == 7662

    bd_h1 = pcm.extract_manifest_breakdown(params)
    prep_h1 = pcm.compute_prep_protocol_costs(params, lock_keys=2)
    bd_base = pcm.extract_manifest_breakdown(p6.INKPOOL_BLIND_2PC_ZEROGRIND_128)

    assert j_hcom == 273 and j_ch1 == 20 and j_hv == 46 and j_ch2 == 1 and j_total == 340
    assert bd_h1["sbox_stats"]["total_sboxes_exact"] == 3 * n_rain_direct + 24 * j_total == 31_146
    assert bd_h1["frob_tuples"] == 311_460
    assert bd_h1["standard_beaver_triples"] == 78_274
    assert bd_h1["total_gf128_mul_triples"] == 389_734

    triple_drop_x = bd_base["total_gf128_mul_triples"] / bd_h1["total_gf128_mul_triples"]
    p_stage1 = math.comb(params.tau, 2) * (2.0**-144) + params.tau * (2.0**-256)
    stage1_bits = -math.log2(p_stage1)

    return {
        "profile": params.name,
        "cf_profile": ZEROGRIND_CF_H1_NAME,
        "tau": params.tau,
        "k_depths": list(params.k_depths),
        "total_leaves": params.total_leaves,
        "b_chal_bits": params.b_chal_bits,
        "t_open": params.t_open,
        "w_grind": params.w_grind,
        "sig_bytes": params.sig_bytes,
        "pk_bytes": params.pk_bytes,
        "sk_bytes": params.sk_bytes,
        "n_rain128_evals": n_rain_direct,
        "j_hcom": j_hcom,
        "j_ch1": j_ch1,
        "j_hv": j_hv,
        "j_ch2": j_ch2,
        "j_total": j_total,
        "n_sbox_total": bd_h1["sbox_stats"]["total_sboxes_exact"],
        "n_frob_tuples": bd_h1["frob_tuples"],
        "n_ordinary_beaver": bd_h1["standard_beaver_triples"],
        "total_gf128_mul_triples": bd_h1["total_gf128_mul_triples"],
        "baseline_gf128_mul_triples": bd_base["total_gf128_mul_triples"],
        "triple_reduction_factor": round(triple_drop_x, 2),
        "stage1_soundness_bits": round(stage1_bits, 2),
        "stage2_soundness_bits": float(params.rom_stage2_bits),
        "manifest_breakdown": bd_h1,
        "prep_cost_model": prep_h1,
    }


def _count_live_h1_rain_and_jive(
    sk: bytes, pk: bytes, msg: bytes, sid: bytes, d_seed: bytes, s_rand: bytes, u_rand: bytes
) -> tuple[int, int, int]:
    """Instrument `SinglePartySPDZMachine` generators during live H1 2PC to count exact Rain/Jive blocks."""
    p = INKPOOL_BLIND_2PC_ZEROGRIND_H1
    orig_rain = cf.SinglePartySPDZMachine.eval_rain128_gen
    orig_jive = cf.SinglePartySPDZMachine.eval_jive1024_gen
    counts = {"rain": 0, "jive_hcom": 0, "jive_all": 0}

    def _wrapped_rain(self_m: Any, phase: str, seeds: Any, salt_rcs: Any, desc_u64: Any, **kw: Any) -> Any:
        if self_m.role == "S":
            counts["rain"] += len(seeds)
        return (yield from orig_rain(self_m, phase, seeds, salt_rcs, desc_u64, **kw))

    def _wrapped_jive(self_m: Any, phase: str, blocks: Any, domain: bytes, **kw: Any) -> Any:
        if self_m.role == "S":
            nb = len(blocks) // 8
            counts["jive_all"] += nb
            if phase.startswith("Hcom|"):
                counts["jive_hcom"] += nb
        return (yield from orig_jive(self_m, phase, blocks, domain, **kw))

    cf.SinglePartySPDZMachine.eval_rain128_gen = _wrapped_rain  # type: ignore[method-assign]
    cf.SinglePartySPDZMachine.eval_jive1024_gen = _wrapped_jive  # type: ignore[method-assign]
    try:
        cf.execute_cf_2pc_session(
            p, sk, pk, msg, sid=sid, dealer_seed=d_seed, signer_rand=s_rand, user_rand=u_rand
        )
    finally:
        cf.SinglePartySPDZMachine.eval_rain128_gen = orig_rain  # type: ignore[method-assign]
        cf.SinglePartySPDZMachine.eval_jive1024_gen = orig_jive  # type: ignore[method-assign]
    return counts["rain"], counts["jive_hcom"], counts["jive_all"]


def run_h1_live_2pc_and_parity() -> dict[str, Any]:
    """Run live full-scale 128-bit `ZeroGrind-CF-H1` 2PC blind issuance and verify parity & wire metrics."""
    p = INKPOOL_BLIND_2PC_ZEROGRIND_H1
    eng = cf._get_engine(p)
    pk, sk = eng.keygen(b"p8-h1-live-kg")
    msg = b"InkPool-Phase8-ZeroGrind-CF-H1|Live-Full-Scale-Message"
    s_rand = b"p8-h1-live-s"
    u_rand = b"p8-h1-live-u"

    t0 = time.perf_counter()
    sig_cf, wstats = cf.execute_cf_2pc_session(
        p,
        sk,
        pk,
        msg,
        dealer_seed=b"p8-h1-live-d",
        signer_rand=s_rand,
        user_rand=u_rand,
        record_signer_view=False,
        record_otp_samples=True,
    )
    live_wall_s = round(time.perf_counter() - t0, 3)
    gc.collect()

    assert len(wstats.sid) == 32, "Default sid must be 256 bits"
    exp_s = p6._shake256(b"InkPool-H31-SignerSess|" + s_rand, 32)
    exp_u = p6._shake256(b"InkPool-H31-UserSess|" + u_rand, 32)
    j_salt = bytes(a ^ b for a, b in zip(exp_s[:16], exp_u[:16], strict=True))
    j_seed = bytes(a ^ b for a, b in zip(exp_s[16:], exp_u[16:], strict=True))
    sig_single = eng.sign_with_seeds(sk, msg, j_salt, j_seed)

    ok_verify = eng.verify(pk, msg, sig_cf)
    bad = bytearray(sig_cf)
    bad[len(bad) // 2] ^= 0x01
    bad_rejected = not eng.verify(pk, msg, bytes(bad))

    assert len(pk) == 53 and len(sk) == 117 and len(sig_cf) == 4790
    assert sig_cf == sig_single
    assert ok_verify and bad_rejected
    assert wstats.rounds == 721
    assert wstats.nyberg_inversions == 31_146
    assert wstats.beaver_triples == 389_734
    assert wstats.public_W_Xrho_openings == 0
    assert wstats.post_release_rounds == 0
    assert wstats.post_release_aborts_possible == 0
    assert wstats.signer_terminated_at_unlock
    assert hmac.compare_digest(wstats.transcript_digest_s, wstats.transcript_digest_u)

    # Confirm exact live Rain-128 & RainJive-1024 counts
    n_rain_live, j_hcom_live, j_all_live = _count_live_h1_rain_and_jive(
        sk, pk, msg, b"p8-h1-instr-sid", b"p8-h1-instr-d", s_rand, u_rand
    )
    assert n_rain_live == 7662 and j_hcom_live == 273 and j_all_live == 340

    otp_bytes = b"".join(p6.u64pairs_to_bytes(arr) for arr in wstats.opened_nyberg_otp_samples)
    otp_chi2, otp_mean = cf._chi2_byte_uniformity(otp_bytes)
    assert otp_chi2 < 350.0 and 0.49 <= otp_mean <= 0.51

    return {
        "profile": p.name,
        "live_wall_sec": live_wall_s,
        "default_sid_bits": len(wstats.sid) * 8,
        "pk_bytes": len(pk),
        "sk_bytes": len(sk),
        "sig_bytes": len(sig_cf),
        "wire_rounds": wstats.rounds,
        "signer_to_user_bytes": wstats.s_to_u_bytes,
        "user_to_signer_bytes": wstats.u_to_s_bytes,
        "total_online_bytes": wstats.total_online_bytes,
        "total_online_MB": round(wstats.total_online_bytes / 1e6, 2),
        "n_rain128_live": n_rain_live,
        "j_hcom_live": j_hcom_live,
        "j_total_live": j_all_live,
        "nyberg_inversions": wstats.nyberg_inversions,
        "beaver_triples": wstats.beaver_triples,
        "public_W_Xrho_openings": wstats.public_W_Xrho_openings,
        "post_release_rounds": wstats.post_release_rounds,
        "post_release_aborts_possible": wstats.post_release_aborts_possible,
        "bit_exact_single_party_parity": True,
        "standard_verify_pass": ok_verify,
        "tampered_sig_rejected": bad_rejected,
        "s_u_transcript_digests_equal": True,
        "opened_nyberg_otp_chi2_df255": otp_chi2,
        "opened_nyberg_otp_bit_mean": otp_mean,
        "sig_sha256": cf._sha256_hex(sig_cf),
    }


def run_h1_active_tamper_suite() -> dict[str, Any]:
    """Run all 7 active tamper/abort vectors on full 128-bit `ZeroGrind-CF-H1`."""
    p = INKPOOL_BLIND_2PC_ZEROGRIND_H1
    eng = cf._get_engine(p)
    pk, sk = eng.keygen(b"p8-h1-tamper-kg")
    msg = b"ZeroGrind-CF-H1-Tamper-Message"

    tamper_cases = [
        ("malicious_signer_wrong_sk", "malicious_signer_wrong_sk", None),
        ("malicious_user_input_non_bool", "malicious_user_input_non_bool", None),
        ("tamper_private_output_S", "tamper_private_output_S", None),
        ("forged_precommitted_s_lock_S", "forged_precommitted_s_lock_S", None),
        ("tamper_post_mac_unlock_S", "tamper_post_mac_unlock_S", None),
        ("rushing_mac_bypass_attempt_U", "rushing_mac_bypass_attempt_U", None),
        ("wire_flip_QS_R1_U", None, "QS|R1"),
    ]
    vectors: dict[str, str] = {}
    for idx, (lbl, fmode, wf) in enumerate(tamper_cases):
        aborted = False
        err_msg = ""
        try:
            cf.execute_cf_2pc_session(
                p,
                sk,
                pk,
                msg,
                sid=f"p8-h1-t-{idx}".encode(),
                dealer_seed=f"p8-h1-td-{idx}".encode(),
                signer_rand=f"p8-h1-ts-{idx}".encode(),
                user_rand=f"p8-h1-tu-{idx}".encode(),
                fault_mode=fmode,
                wire_flip_phase=wf,
            )
        except p6.SPDZProtocolAbortError as exc:
            aborted = True
            err_msg = str(exc)
        assert aborted, f"H1 tamper vector {lbl} not caught!"
        vectors[lbl] = (
            f"REJECTED_BY_USER_DV_SVOLE_LOCK ({err_msg})"
            if lbl in ("forged_precommitted_s_lock_S", "tamper_post_mac_unlock_S")
            else f"ABORTED_PRE_UNLOCK_PHASE2 ({err_msg})"
        )

    # Also check pre-agreed pk mismatch and cross-sid mismatch on H1
    pk_alt, _ = eng.keygen(b"p8-h1-alt-kg")
    pk_mis = False
    try:
        cf.execute_cf_2pc_session(p, sk, pk, msg, pk_s_user=pk_alt)
    except p6.SPDZProtocolAbortError:
        pk_mis = True
    assert pk_mis

    sid_mis = False
    try:
        cf.execute_cf_2pc_session(
            p, sk, pk, msg, sid=b"h1-sid-A", sid_u=b"h1-sid-B", dealer_seed=b"h1-sd-d", signer_rand=b"h1-sd-s", user_rand=b"h1-sd-u"
        )
    except p6.SPDZProtocolAbortError:
        sid_mis = True
    assert sid_mis

    return {
        "profile_tested": p.name,
        "total_tamper_vectors": len(tamper_cases),
        "caught_total": len(vectors),
        "catch_rate": f"{len(vectors)}/{len(tamper_cases)} (100.0%)",
        "pk_mismatch_aborted": pk_mis,
        "sid_mismatch_aborted": sid_mis,
        "post_release_signer_aborts": 0,
        "vectors": vectors,
    }


def run_h1_black_box_omuf_suite() -> dict[str, Any]:
    """
    Verify wire-isolated `BlackBoxCFSimulator` concurrent OMUF on full 128-bit `ZeroGrind-CF-H1`
    (2 honest + 4 malicious interleaved sessions + custom forged MAC + asymmetric S->U + OutLocked|P2 flip).
    """
    p = INKPOOL_BLIND_2PC_ZEROGRIND_H1
    eng = cf._get_engine(p)
    pk, sk = eng.keygen(b"p8-h1-bb-kg")
    oracle_state: dict[str, Any] = {"calls": 0, "mus": []}

    def _prehash_oracle(mu: bytes) -> bytes:
        oracle_state["calls"] += 1
        oracle_state["mus"].append(mu)
        return eng.sign_prehash(sk, mu, opt_rand=f"p8-h1-orc-{oracle_state['calls']}".encode())

    mal_modes = [
        ("malicious_user_input_non_bool", None),
        ("rushing_mac_bypass_attempt_U", None),
        ("user_abort_at_Phase2_MacZeroOpen", None),
        (None, "QS|R1"),
    ]
    sessions: list[dict[str, Any]] = []
    for i in range(6):
        is_hon = i < 2
        m_i = f"H1-Concurrent-Honest-{i}".encode() if is_hon else f"H1-Concurrent-Mal-{i}".encode()
        fm_i, wf_i = (None, None) if is_hon else mal_modes[i - 2]
        sid_i = p6._shake256(f"p8-h1-bb-sid-{i}".encode(), 32)
        sim_i = cf.BlackBoxCFSimulator(p, sid_i, pk, f"p8-h1-d-{i}".encode(), _prehash_oracle, f"p8-h1-sim-{i}".encode())
        usr_i = cf.OpaqueUserSession(
            p, sid_i, pk, m_i, sim_i.user_tape_for_delivery, sim_i.user_lock_for_delivery, f"p8-h1-u-{i}".encode(), fault_mode=fm_i
        )
        sessions.append({"honest": is_hon, "msg": m_i, "sim": sim_i, "usr": usr_i, "wf": wf_i, "wstats": cf.CFWireStats()})

    while any(s["sim"].pending_s_req[1] != "MAC-CoinCom" for s in sessions):
        for s in sessions:
            if s["sim"].pending_s_req[1] != "MAC-CoinCom":
                done, sn, un, _ = cf.pump_cf_wire_step(
                    s["sim"]._s_gen, s["sim"].pending_s_req, s["usr"]._gen, s["usr"].pending_req, s["wstats"], wire_flip_phase=s["wf"]
                )
                assert (not done) and sn is not None and un is not None
                s["sim"].pending_s_req = sn
                s["usr"].pending_req = un

    assert oracle_state["calls"] == 0

    honest_valid = 0
    mal_zero_q = 0
    for idx in (2, 0, 3, 4, 1, 5):
        s = sessions[idx]
        if s["honest"]:
            while True:
                done, sn, un, sig = cf.pump_cf_wire_step(
                    s["sim"]._s_gen, s["sim"].pending_s_req, s["usr"]._gen, s["usr"].pending_req, s["wstats"]
                )
                if done:
                    assert sig is not None and s["sim"].oracle_queried and eng.verify(pk, s["msg"], sig)
                    honest_valid += 1
                    break
                assert sn is not None and un is not None
                s["sim"].pending_s_req = sn
                s["usr"].pending_req = un
        else:
            aborted = False
            try:
                while True:
                    done, sn, un, _ = cf.pump_cf_wire_step(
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

    assert honest_valid == 2 and mal_zero_q == 4 and oracle_state["calls"] == 2
    assert sessions[2]["sim"].malformed_non_boolean_input is True and sessions[2]["sim"].extracted_mu is None

    def _custom_forged_mac(_gammas: np.ndarray, force_forged_sigma: bytes | None = None) -> tuple[bytes, bytes, bytes]:
        _ = force_forged_sigma
        return b"\x00" * 32, b"\xDE" * 16, b"\xAD" * 32

    c_ab, c_q = cf._run_bb_single_malicious(
        p, pk, _prehash_oracle, p6._shake256(b"h1-cm", 32), b"h1-cm-d", b"h1-cm-s", b"h1-cm-u", b"H1-CM", override_mac_fn=_custom_forged_mac
    )
    a_ab, a_q = cf._run_bb_single_malicious(
        p, pk, _prehash_oracle, p6._shake256(b"h1-as", 32), b"h1-as-d", b"h1-as-s", b"h1-as-u", b"H1-AS", wire_flip_phase="OutLocked|P2", wire_flip_direction="S_to_U"
    )
    assert c_ab and not c_q and a_ab and not a_q and oracle_state["calls"] == 2

    return {
        "profile_tested": p.name,
        "honest_interleaved_valid_sigs": honest_valid,
        "malicious_aborted_zero_oracle_queries": mal_zero_q,
        "total_oracle_queries_consumed": oracle_state["calls"],
        "custom_forged_mac_aborted_zero_queries": c_ab and not c_q,
        "asymmetric_s_to_u_aborted_zero_queries": a_ab and not a_q,
        "non_bool_input_kept_invalid": True,
        "post_release_rounds": 0,
    }


def run_h1_hvzk_and_2fork_suite() -> dict[str, Any]:
    """Verify full 128-bit `ZeroGrind-CF-H1` HVZK ROM-programming & 2-Fork MQ witness extraction."""
    p = INKPOOL_BLIND_2PC_ZEROGRIND_H1
    eng = cf._get_engine(p)
    pk, sk = eng.keygen(b"p8-h1-hvzk-kg")
    target_mu = eng.message_digest_mu(eng.pk_transcript_digest(pk), b"H1-HVZK-Target-Message")
    param_tag = eng._param_tag
    prims = eng.prims

    hvzk_sig, ch2_in, hvzk_c2 = cf._hvzk_simulate_sign_prehash(eng, pk, target_mu, b"p8-h1-hvzk-0")
    assert len(hvzk_sig) == 4790
    orig_jive = prims.eval_jive1024_batch_clear

    def _rom_jive(blocks_u64: np.ndarray, domain: bytes) -> np.ndarray:
        if domain == b"InkPool-RT-Ch2|" + param_tag and blocks_u64.shape == (1, 16) and (
            np.ascontiguousarray(blocks_u64, dtype="<u8").tobytes() == ch2_in
        ):
            return hvzk_c2.copy()
        return orig_jive(blocks_u64, domain)

    prims.eval_jive1024_batch_clear = _rom_jive  # type: ignore[method-assign]
    try:
        hvzk_ok = eng.verify_prehash(pk, target_mu, hvzk_sig)
    finally:
        prims.eval_jive1024_batch_clear = orig_jive  # type: ignore[method-assign]
    assert hvzk_ok

    # 2-Fork witness extraction on full 168-bit MQ witness
    salt_f = b"\x33" * 16
    root_f = b"\x44" * 16
    sig_f1 = eng.sign_prehash_with_seeds(sk, target_mu, salt_f, root_f)
    c2_f1 = sig_f1[16:48]
    c2_f2_mut = bytearray(c2_f1)
    c2_f2_mut[0] ^= 0x01
    c2_f2 = bytes(c2_f2_mut)
    d_0_f = sig_f1[48 : 48 + p.wit_bytes]
    cov_off = 48 + p.wit_bytes + p.uchk_bytes + p.a1_bytes + (p.tau - 1) * p.ell_bytes
    cov1 = p6.unpack_fixed_cover(sig_f1[cov_off : cov_off + p.t_open * 16], p.b_chal_bits, p.t_open)
    assert cov1 is not None
    d1_res = eng._derive_deltas_clear(p6.bytes_to_u64pairs(c2_f1).reshape(1, 4)[0])
    d2_res = eng._derive_deltas_clear(p6.bytes_to_u64pairs(c2_f2).reshape(1, 4)[0])
    assert d1_res is not None and d2_res is not None
    deltas_1, deltas_2 = d1_res[0], d2_res[0]
    assert deltas_1[0] != deltas_2[0]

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
        "profile_tested": p.name,
        "hvzk_rom_verify_pass": hvzk_ok,
        "two_fork_mq168_witness_extracted": True,
        "extracted_matches_sk": True,
        "hvzk_sig_bytes": len(hvzk_sig),
        "hvzk_sig_sha256": cf._sha256_hex(hvzk_sig),
    }


def run_h1_blindness_unlinkability_suite(n_pairs: int = 3) -> dict[str, Any]:
    """Verify blinding, unlinkability, OTP/RX uniformity, and abort-independence on full 128-bit H1."""
    p = INKPOOL_BLIND_2PC_ZEROGRIND_H1
    eng = cf._get_engine(p)
    pk, sk = eng.keygen(b"p8-h1-blind-kg")
    m0 = b"\x00" * 64
    m1 = b"\xFF" * 64
    all_rx = bytearray()
    all_otp = bytearray()
    sig_corrs: list[float] = []

    for trial in range(n_pairs):
        fixed_s_rand = p6._shake256(f"p8-h1-det-s-{trial}".encode(), 32)
        msgs = (m0, m1) if (trial & 1) == 0 else (m1, m0)
        views: list[bytes] = []
        sigs: list[bytes] = []
        for sub_i in (0, 1):
            sig, ws = cf.execute_cf_2pc_session(
                p,
                sk,
                pk,
                msgs[sub_i],
                dealer_seed=f"p8-h1-bld-{trial}-{sub_i}".encode(),
                signer_rand=fixed_s_rand,
                user_rand=f"p8-h1-blu-{trial}-{sub_i}".encode(),
                record_signer_view=True,
                record_otp_samples=True,
            )
            assert eng.verify(pk, msgs[sub_i], sig)
            rx_buf = b"".join(ws.signer_rx_view)
            views.append(rx_buf)
            sigs.append(sig)
            all_rx.extend(rx_buf[:8192])
            for arr in ws.opened_nyberg_otp_samples:
                all_otp.extend(p6.u64pairs_to_bytes(arr))

        v0_bits = np.unpackbits(np.frombuffer(views[0][: len(sigs[0])], dtype=np.uint8)).astype(np.float64)
        s0_bits = np.unpackbits(np.frombuffer(sigs[0], dtype=np.uint8)).astype(np.float64)
        s1_bits = np.unpackbits(np.frombuffer(sigs[1], dtype=np.uint8)).astype(np.float64)
        sig_corrs.append(abs(float(np.corrcoef(v0_bits, s0_bits)[0, 1])))
        sig_corrs.append(abs(float(np.corrcoef(v0_bits, s1_bits)[0, 1])))

    abort_outcomes: list[bool] = []
    for sub_m in (m0, m1):
        ab = False
        try:
            cf.execute_cf_2pc_session(
                p,
                sk,
                pk,
                sub_m,
                sid=b"p8-h1-bl-abort",
                dealer_seed=b"p8-h1-bld-abort",
                signer_rand=b"p8-h1-bls-abort",
                user_rand=b"p8-h1-blu-abort",
                fault_mode="tamper_post_mac_unlock_S",
            )
        except p6.SPDZProtocolAbortError:
            ab = True
        abort_outcomes.append(ab)
    assert abort_outcomes == [True, True]

    otp_chi2, otp_mean = cf._chi2_byte_uniformity(bytes(all_otp))
    rx_chi2, rx_mean = cf._chi2_byte_uniformity(bytes(all_rx))
    max_corr = round(max(sig_corrs), 5)
    assert otp_chi2 < 350.0 and rx_chi2 < 350.0
    assert 0.49 <= otp_mean <= 0.51 and 0.49 <= rx_mean <= 0.51
    assert max_corr < 0.08

    return {
        "profile_tested": p.name,
        "paired_sessions": n_pairs,
        "public_W_Xrho_openings": 0,
        "opened_nyberg_otp_bytes_tested": len(all_otp),
        "opened_nyberg_otp_chi2_df255": otp_chi2,
        "opened_nyberg_otp_bit_mean": otp_mean,
        "signer_rx_bytes_tested": len(all_rx),
        "signer_rx_chi2_df255": rx_chi2,
        "signer_rx_bit_mean": rx_mean,
        "max_abs_view_to_sig_corr": max_corr,
        "malicious_abort_identical_across_m0_m1": True,
    }


def run_all_h1_suites(*, quick: bool = False) -> dict[str, Any]:
    """Run all `ZeroGrind-CF-H1` verification suites and return structured results."""
    t0 = time.perf_counter()
    metrics = count_h1_circuit_metrics()
    live = run_h1_live_2pc_and_parity()
    hvzk = run_h1_hvzk_and_2fork_suite()
    if quick:
        tamper = None
        bb = None
        blind = None
    else:
        tamper = run_h1_active_tamper_suite()
        bb = run_h1_black_box_omuf_suite()
        blind = run_h1_blindness_unlinkability_suite(n_pairs=3)
    return {
        "schema_version": "phase8-op1-h1-v1.0",
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "circuit_and_prep_metrics": metrics,
        "live_2pc_and_parity": live,
        "hvzk_and_2fork_extraction": hvzk,
        "active_tamper_suite": tamper,
        "black_box_concurrent_omuf_suite": bb,
        "blindness_unlinkability_suite": blind,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="ZeroGrind-CF-H1 (tau=26, L=816) End-to-End Suite")
    parser.add_argument("--quick", action="store_true", help="Run metrics + live 2PC + HVZK/2-Fork only")
    args = parser.parse_args(argv)
    res = run_all_h1_suites(quick=args.quick)
    m = res["circuit_and_prep_metrics"]
    lv = res["live_2pc_and_parity"]
    print(
        f"[PASS ZeroGrind-CF-H1] N_Rain={m['n_rain128_evals']}, J_Hcom={m['j_hcom']}, "
        f"Triples={m['total_gf128_mul_triples']:,} ({m['triple_reduction_factor']}x drop), "
        f"Offline={m['prep_cost_model']['preprocessing_regimes']['Ferret_sVOLE_SilentMASCOT_0Ring']['total_GB']:.2f} GB "
        f"(tau4_single={m['prep_cost_model']['mascot_single_correction_sensitivity']['single_correction_tau4']['total_GB']:.2f} GB), "
        f"Online={lv['total_online_MB']:.2f} MB, Rounds={lv['wire_rounds']}, Sig={lv['sig_bytes']} B "
        f"in {res['elapsed_sec']}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

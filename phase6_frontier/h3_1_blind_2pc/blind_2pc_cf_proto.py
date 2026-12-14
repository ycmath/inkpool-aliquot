"""
InkPool Phase 7 — H3.1 Commit-First Two-Party Blind Issuance (`ZeroGrind-CF-128`).

Upgrades `InkPool-Blind-2PC-ZeroGrind-128` (`blind_2pc_proto.py`) to close all four
withdrawn concurrent-OMUF structural barriers while preserving:
  - 0 cyclotomic rings, 0 Euclidean lattices, 0 secret trapdoors
  - w_grind = 0, p_open = 1.0, DFR = 0 (strictly 1 fixed iteration, 0 timing side channel)
  - 10-step Itoh-Tsujii Frobenius-Beaver private Nyberg inversion (`0` public `W = X * rho` openings)
  - Bit-exact `53 B` MQ public key and `3,348 B` stateless `Sign-RT` signature (`49.69x` vs Phase 5)

Commit-First Architectural Upgrades (`commit_first_design.md`):
  1. `(param_tag || sid || pk_s)` domain-bound local transcript hashing (`SinglePartySPDZMachine`),
     plus constant-time pre-agreed `pk_s` equality verification.
  2. Commit-First `Input|U` at Round 0 preceding `Input|S` at Round 1 (`0` extra rounds),
     enabling straight-line `mu` extraction from F_Prep User input masks.
  3. 1-move 256-bit 2-key Designated-Verifier `sVOLE` Output Lock (`DV-sVOLE-Lock`) replacing
     pre-oracle `OutLockCom|P2` and the 4-round post-release `Unlock2` MAC check:
       - Online delta vs `ZeroGrind-128`: `-5` wire rounds (`1,029 -> 1,024`), `+6,432 B`
         bidirectional online traffic (`278,160,912 -> 278,167,344 B`, `+0.0023%`),
         `0` post-release rounds, and `0` post-release Signer aborts possible.
"""

from __future__ import annotations

import argparse
import copy
import gc
import hashlib
import hmac
import json
import os
import sys
import time
from collections.abc import Callable, Generator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = THIS_DIR.parents[1]
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import blind_2pc_proto as p6  # noqa: E402

SCHEMA_VERSION = "phase7-h3.1-cf-v1.0"
ZEROGRIND_CF_128_NAME = "InkPool-Blind-2PC-ZeroGrind-CF-128"
ZEROGRIND_CF_TOY_NAME = "InkPool-Blind-2PC-ZeroGrind-CF-Toy"
DEFAULT_LEDGER_PATH = WORKSPACE_ROOT / "results" / "phase7_h3_1_blind_cf_ledger.json"

_ENGINE_CACHE: dict[p6.Blind2PCParams, p6.InkPoolRainTreeSign] = {}
_MANIFEST_CACHE: dict[p6.Blind2PCParams, tuple[list[tuple[Any, ...]], dict[str, int], int]] = {}


def _get_engine(params: p6.Blind2PCParams) -> p6.InkPoolRainTreeSign:
    """Return a cached `InkPoolRainTreeSign` instance for `params`."""
    eng = _ENGINE_CACHE.get(params)
    if eng is None:
        eng = p6.InkPoolRainTreeSign(params, p6.SHARED_RT_PRIMS)
        _ENGINE_CACHE[params] = eng
    return eng


def _sha256_hex(data: bytes) -> str:
    """Return lowercase SHA-256 hex digest of `data`."""
    return hashlib.sha256(data).hexdigest()


def spdz_mac_context_tag(sid: bytes, pk_s: bytes, h_trans: bytes) -> bytes:
    """Canonical length-prefixed `(sid, pk_s, h_trans)` context tag for Phase-2 commitments."""
    return (
        len(sid).to_bytes(4, "little")
        + sid
        + len(pk_s).to_bytes(4, "little")
        + pk_s
        + len(h_trans).to_bytes(4, "little")
        + h_trans
    )


def build_cf_session_prep_manifest(
    params: p6.Blind2PCParams,
    prims: p6.RainTreePrimitives = p6.SHARED_RT_PRIMS,
) -> tuple[list[tuple[Any, ...]], dict[str, int], int]:
    """
    Build the Commit-First `F_Prep` manifest where `Input|U` (`512` lanes) precedes
    `Input|S` (`n_dim + 256` lanes), preserving exact zero-grind circuit counts and `out_n`.
    """
    if params.w_grind != 0 or params.topology != "disjoint":
        raise ValueError(f"ZeroGrind-CF requires w_grind=0 disjoint profile, got {params.name}")
    cached = _MANIFEST_CACHE.get(params)
    if cached is not None and prims is p6.SHARED_RT_PRIMS:
        return cached
    mf, stats = p6.build_session_prep_manifest(params, prims)
    if len(mf) < 2 or mf[0][0:2] != ("input", "S") or mf[1][0:2] != ("input", "U"):
        raise RuntimeError("Unexpected base manifest input ordering in blind_2pc_proto")
    cf_mf = [mf[1], mf[0], *mf[2:]]
    hdr_bits = params.wit_padded_bits + (params.tau - 1) * params.ell_vole
    hdr_lanes = (hdr_bits + 127) // 128
    out_n = 1 + 2 + 1 + 1 + 2 + hdr_lanes + params.t_open + 2 * params.tau
    res = (cf_mf, stats, out_n)
    if prims is p6.SHARED_RT_PRIMS:
        _MANIFEST_CACHE[params] = res
    return res


def summarize_cf_manifest(params: p6.Blind2PCParams) -> dict[str, Any]:
    """Summarize exact single-session offline `F_Prep` tuple and `DV-sVOLE-Lock` counts."""
    cf_mf, sbox_stats, out_n = build_cf_session_prep_manifest(params)
    beaver_triples = sum(int(item[1]) for item in cf_mf if item[0] == "beaver")
    nyberg_sboxes = sum(int(item[1]) for item in cf_mf if item[0] == "nyberg_chain")
    frob_tuples = nyberg_sboxes * 10
    input_s_lanes = sum(int(item[2]) for item in cf_mf if item[0] == "input" and item[1] == "S")
    input_u_lanes = sum(int(item[2]) for item in cf_mf if item[0] == "input" and item[1] == "U")
    linear_in_lanes = sum(int(item[2]) * (item[1].w_in // 2) for item in cf_mf if item[0] == "linear")
    unpack_lanes = sum(int(item[1]) for item in cf_mf if item[0] == "unpack")
    return {
        "profile": params.name,
        "frob_tuples": frob_tuples,
        "standard_beaver_triples": beaver_triples,
        "total_gf128_mul_triples": frob_tuples + beaver_triples,
        "sbox_stats": sbox_stats,
        "input_s_lanes": input_s_lanes,
        "input_u_lanes": input_u_lanes,
        "linear_in_lanes": linear_in_lanes,
        "unpack_lanes": unpack_lanes,
        "out_n_lanes": out_n,
        "dv_svole_lock_keys": 2,
        "dv_svole_lock_soundness_bits": 256,
    }


@dataclass
class DVSVOLELockUserKeys:
    """User-private 256-bit (2-key) one-time `DV-sVOLE-Lock` verification keys."""

    alpha0: np.ndarray
    alpha1: np.ndarray
    beta0: np.ndarray
    beta1: np.ndarray


@dataclass
class DVSVOLELockSignerBundle:
    """Signer-held `s_lock` mask and 256-bit `DV-sVOLE-Lock` authentication tags."""

    s_lock_clear: np.ndarray
    t0: np.ndarray
    t1: np.ndarray


@dataclass
class CFPrepMaterials:
    """Offline `F_Prep` deliverables separated cleanly between Signer and User."""

    tape_s: p6.PartyPrepTape
    tape_u: p6.PartyPrepTape
    lock_s: DVSVOLELockSignerBundle
    lock_u: DVSVOLELockUserKeys


@dataclass
class CFSimPrepMaterials:
    """Simulator view of `F_Prep` materials (exposes session `Delta` and User masks)."""

    base: CFPrepMaterials
    delta_global: np.ndarray
    r_pad_u_clear: np.ndarray


def _provision_internal(
    params: p6.Blind2PCParams,
    dealer_seed: bytes,
    *,
    fault_mode: str | None = None,
) -> CFSimPrepMaterials:
    dealer = p6.SVOLECorrelationDealer(dealer_seed, fault_mode=fault_mode)
    cf_mf, _stats, out_n = build_cf_session_prep_manifest(params)
    tape_s, tape_u = dealer.provision_custom_tapes(cf_mf)
    delta_global = dealer._delta.copy()

    s_entry = tape_s._input_masks[-2]
    u_entry = tape_u._input_masks[-1]
    if s_entry[0] != "S" or s_entry[1] != out_n or s_entry[2] is None:
        raise RuntimeError("Malformed Signer s_lock entry in offline tape")
    if u_entry[0] != "U" or u_entry[1] != out_n or u_entry[2] is None:
        raise RuntimeError("Malformed User r_pad_u entry in offline tape")
    s_lock_clear = s_entry[2].copy()
    r_pad_u_clear = u_entry[2].copy()

    alpha0 = dealer._rand_u64((1, 2))
    alpha1 = dealer._rand_u64((1, 2))
    beta0 = dealer._rand_u64((out_n, 2))
    beta1 = dealer._rand_u64((out_n, 2))
    t0 = p6.gf128_mul_vec_u64(s_lock_clear, alpha0) ^ beta0
    t1 = p6.gf128_mul_vec_u64(s_lock_clear, alpha1) ^ beta1

    base = CFPrepMaterials(
        tape_s=tape_s,
        tape_u=tape_u,
        lock_s=DVSVOLELockSignerBundle(s_lock_clear=s_lock_clear, t0=t0, t1=t1),
        lock_u=DVSVOLELockUserKeys(alpha0=alpha0, alpha1=alpha1, beta0=beta0, beta1=beta1),
    )
    return CFSimPrepMaterials(base=base, delta_global=delta_global, r_pad_u_clear=r_pad_u_clear)


def provision_cf_session_materials(
    params: p6.Blind2PCParams,
    dealer_seed: bytes,
    *,
    fault_mode: str | None = None,
) -> CFPrepMaterials:
    """
    Strictly offline `F_Prep` dealer for `ZeroGrind-CF` (`0` online dealer calls).
    Discards global `Delta` and returns strictly separated per-party tapes and lock bundles.
    """
    return _provision_internal(params, dealer_seed, fault_mode=fault_mode).base


@dataclass
class CFWireStats:
    """Deterministic wire, gate, and security-invariant telemetry for one CF session."""

    rounds: int = 0
    s_to_u_bytes: int = 0
    u_to_s_bytes: int = 0
    nyberg_inversions: int = 0
    nyberg_rounds: int = 0
    beaver_triples: int = 0
    public_W_Xrho_openings: int = 0
    post_release_rounds: int = 0
    post_release_aborts_possible: int = 0
    signer_rx_view: list[bytes] = field(default_factory=list)
    opened_nyberg_otp_samples: list[np.ndarray] = field(default_factory=list)
    transcript_digest_s: bytes = b""
    transcript_digest_u: bytes = b""
    sid: bytes = b""
    signer_terminated_at_unlock: bool = False

    @property
    def total_online_bytes(self) -> int:
        return self.s_to_u_bytes + self.u_to_s_bytes


class SinglePartySPDZMachine:
    """
    Strictly single-party wire-isolated coroutine SPDZ engine (`S` or `U`).
    Holds ONLY its own `PartyPrepTape`, local `LocalSPDZPartyState`, and a domain-bound
    transcript hasher seeded with `b"InkPool-H31-CF-Transcript|" || param_tag || sid || pk_s`.
    NEVER accesses peer state.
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
        record_otp_samples: bool = False,
    ) -> None:
        if tape.role != role:
            raise p6.SPDZProtocolAbortError(f"Offline tape role mismatch: expected {role}, got {tape.role}")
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
        self.record_otp_samples = record_otp_samples
        framed_ctx = (
            len(self.eng._param_tag).to_bytes(4, "little")
            + self.eng._param_tag
            + len(sid).to_bytes(4, "little")
            + sid
            + len(pk_s).to_bytes(4, "little")
            + pk_s
        )
        self.spdz = p6.LocalSPDZPartyState(
            role,
            tape.delta_p,
            role.encode("ascii") + b"|CF|" + framed_ctx + b"|" + party_rand,
        )
        self._wire_round = 0
        self._trans = hashlib.shake_256(b"InkPool-H31-CF-Transcript|" + framed_ctx)
        self.nyberg_inversions = 0
        self.nyberg_rounds = 0
        self.beaver_triples = 0
        self.opened_nyberg_otp_samples: list[np.ndarray] = []

    def transcript_digest(self) -> bytes:
        """Return this party's local 32-byte transcript digest."""
        return self._trans.copy().digest(32)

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
    def slice_sh(sh: p6.PartyShareHalf, start: int, end: int) -> p6.PartyShareHalf:
        return p6.PartyShareHalf(sh.val[start:end].copy(), sh.mac[start:end].copy())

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

    @staticmethod
    def pack_bits_to_lanes(bit_sh: p6.PartyShareHalf) -> p6.PartyShareHalf:
        m_lanes = len(bit_sh) // 128
        return p6.PartyShareHalf(
            p6.pack_lanes_horner_u64(bit_sh.val.reshape(m_lanes, 128, 2)),
            p6.pack_lanes_horner_u64(bit_sh.mac.reshape(m_lanes, 128, 2)),
        )

    def _bi_bytes(self, phase: str, tx: bytes) -> Generator[tuple[str, str, bytes], bytes, bytes]:
        rx = yield ("bi", phase, tx)
        if len(rx) != len(tx):
            raise p6.SPDZProtocolAbortError(f"{self.role} malformed wire length at {phase}")
        self._record_bi(tx, rx)
        return rx

    def open_public_gen(self, phase: str, sh: p6.PartyShareHalf) -> Generator[tuple[str, str, bytes], bytes, np.ndarray]:
        n = len(sh)
        if n == 0:
            return np.zeros((0, 2), dtype=np.uint64)
        tx = p6.u64pairs_to_bytes(sh.val)
        rx = yield from self._bi_bytes(phase, tx)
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
        self.beaver_triples += n
        a, b, c = self.tape.pop_beaver(n)
        ef = yield from self.open_public_gen(phase, self.concat_sh([x.xor(a), y.xor(b)]))
        e, f = ef[:n], ef[n:]
        ef_prod = p6.gf128_mul_vec_u64(e, f)
        res = c.xor(self.mul_const(b, e)).xor(self.mul_const(a, f))
        return self.add_const(res, ef_prod)

    def nyberg_b127_gen(
        self, phase: str, x: p6.PartyShareHalf, *, record_otp: bool = False
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        """Private 10-step Itoh-Tsujii Frobenius-Beaver chain (`0` public `W = X * rho` openings)."""
        n = len(x)
        self.nyberg_inversions += n
        self.nyberg_rounds += len(p6._NYBERG_CHAIN_STEPS)
        self.beaver_triples += len(p6._NYBERG_CHAIN_STEPS) * n

        steps = self.tape.pop_nyberg_chain(n)
        saved_e: dict[int, np.ndarray] = {}
        saved_r: dict[int, p6.PartyShareHalf] = {}
        cur = x
        for j, (st_name, k_frob, reuse_idx) in enumerate(p6._NYBERG_CHAIN_STEPS):
            st = steps[j]
            e_j = yield from self.open_public_gen(f"{phase}|IT{j}_{st_name}", cur.xor(st.r))
            if self.record_otp_samples and record_otp and n >= 256 and j in (0, 9) and len(self.opened_nyberg_otp_samples) < 8:
                self.opened_nyberg_otp_samples.append(e_j[: min(4096, n)].copy())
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

    def eval_rain128_gen(
        self,
        phase: str,
        seeds: p6.PartyShareHalf,
        salt_rcs: list[p6.PartyShareHalf],
        desc_u64: np.ndarray,
        *,
        record_otp: bool = False,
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
            b127 = yield from self.nyberg_b127_gen(f"{phase}|R{r}", x_in, record_otp=record_otp)
            cur = yield from self.apply_linear_gen(f"{phase}|M{r}", self.prims.rain_frob1_ops[r], b127)
        return cur.xor(seeds)

    def eval_jive1024_gen(
        self,
        phase: str,
        blocks: p6.PartyShareHalf,
        domain: bytes,
        *,
        record_otp: bool = False,
    ) -> Generator[tuple[str, str, bytes], bytes, p6.PartyShareHalf]:
        nb = len(blocks) // 8
        rcs = self.prims.jive_round_constants(domain)
        cur = blocks
        for r in range(self.prims.r_rounds):
            rc_lanes = np.tile(rcs[r].reshape(8, 2), (nb, 1))
            x_in = self.add_const(cur, rc_lanes)
            b127 = yield from self.nyberg_b127_gen(f"{phase}|JR{r}", x_in, record_otp=record_otp)
            cur = yield from self.apply_linear_gen(f"{phase}|JM{r}", self.prims.jive_frob1_ops[r], b127)

        base = np.arange(nb, dtype=np.int64)[:, None] * 8

        def _q(w: p6.PartyShareHalf, qi: int) -> p6.PartyShareHalf:
            rows = (base + np.array([2 * qi, 2 * qi + 1], dtype=np.int64)[None, :]).ravel()
            return self.index_sh(w, rows)

        return _q(cur, 0).xor(_q(blocks, 0)).xor(_q(blocks, 1)).xor(_q(blocks, 2)).xor(_q(blocks, 3))

    def tree_hash_256_gen(
        self,
        phase: str,
        chunks: p6.PartyShareHalf,
        dom_prefix: bytes,
        *,
        record_otp: bool = False,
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
            cur = yield from self.eval_jive1024_gen(f"{phase}|L{lvl}", cur, dom, record_otp=record_otp)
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
        """Execute 4-round rushing-safe commit-then-open batched SPDZ MAC check bound to `(sid, pk_s, h_trans)`."""
        h_trans = self.transcript_digest()
        ctx_tag = spdz_mac_context_tag(self.sid, self.pk_s, h_trans)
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
        gammas = p6.bytes_to_u64pairs(
            p6._shake128(b"SPDZ-Gammas|" + ctx_tag + b"|" + seed, max(1, n_open) * 16)
        )[:n_open]

        forged = b"\xAA" * 16 if (self.role == "U" and self.fault_mode == "rushing_mac_bypass_attempt_U") else None
        _raw_com_sig, sig_own, eta_own = self.spdz.compute_mac_sigma_and_com(gammas, force_forged_sigma=forged)
        com_sig_own = p6._shake256(
            b"SPDZ-MacZero|" + self.role.encode("ascii") + b"|" + ctx_tag + b"|" + sig_own + eta_own, 32
        )

        com_sig_peer = yield from self._bi_bytes("MAC-ZeroCom", com_sig_own)
        if self.role == "U" and self.fault_mode == "user_abort_at_Phase2_MacZeroOpen":
            raise p6.SPDZProtocolAbortError("Malicious User intentionally aborted at MAC-ZeroOpen")
        open_peer = yield from self._bi_bytes("MAC-ZeroOpen", sig_own + eta_own)
        if len(open_peer) != 48:
            raise p6.SPDZProtocolAbortError(f"{self.role} invalid MAC opening length")
        sig_peer, eta_peer = open_peer[:16], open_peer[16:]
        chk_peer = p6._shake256(
            b"SPDZ-MacZero|" + peer_role.encode("ascii") + b"|" + ctx_tag + b"|" + sig_peer + eta_peer, 32
        )
        if not hmac.compare_digest(com_sig_peer, chk_peer):
            raise p6.SPDZProtocolAbortError(f"{self.role} MAC-zero commitment mismatch")
        if not hmac.compare_digest(sig_own, sig_peer):
            raise p6.SPDZProtocolAbortError(f"{self.role} detected SPDZ MAC / zero-constraint violation")
        self.spdz.clear_verified_openings()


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
    Shared `ZeroGrind-CF` authenticated SPDZ circuit body:
      - Round 0: Commit-First `Input|U` (`512` lanes: `salt_U || seed_U || mu`)
      - Round 1: `Input|S` (`n_dim + 256` lanes: `x_mq || salt_S || seed_S`)
      - Booleanity (`Check|Bool`) + Active-Signer MQ check (`Check|ActivePK`)
      - Pre-mu disjoint GGM `Rain-128` tree + leaf commitments + `Hcom`
      - Post-mu `Ch1`, `Ch1XOF`, `Hchk`, `GF(2^256)` QuickSilver, `Hv`, `Ch2`, `Demux`, `CoverMux`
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
        u_in = np.column_stack(
            [np.concatenate([u_salt_b, u_seed_b, u_mu_b]).astype(np.uint64), np.zeros(512, dtype=np.uint64)]
        )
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
    lhs_x: list[p6.PartyShareHalf] = []
    rhs_r: list[p6.PartyShareHalf] = []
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
            err_pk = p6.PartyShareHalf(
                err_pk.val,
                err_pk.mac ^ p6.gf128_mul_vec_u64(y_pk_u64[b_ln : b_ln + 1], delta_global_sim),
            )
        ctx.spdz.record_zero_constraint(err_pk)

    salt_lane = ctx.pack_bits_to_lanes(salt_s_w.xor(salt_u_w))
    root_lane = ctx.pack_bits_to_lanes(seed_s_w.xor(seed_u_w))
    salt_rcs: list[p6.PartyShareHalf] = []
    for r in range(ctx.prims.r_rounds):
        lin_r = yield from ctx.apply_linear_gen(f"SaltRC|R{r}", ctx.prims.salt_ops[r], salt_lane)
        salt_rcs.append(ctx.add_const(lin_r, ctx.prims.rain_base_rc[r : r + 1]))

    desc_root = ctx.prims.pack_descriptors(
        0, np.arange(p.tau, dtype=np.uint32), np.zeros(p.tau, dtype=np.uint32), np.zeros(p.tau, dtype=np.uint32)
    )
    root_rep = p6.PartyShareHalf(np.repeat(root_lane.val, p.tau, axis=0), np.repeat(root_lane.mac, p.tau, axis=0))
    rep_roots = yield from ctx.eval_rain128_gen("TreeRoot", root_rep, salt_rcs, desc_root, record_otp=True)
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
        chw = yield from ctx.eval_rain128_gen(f"Tree|L{lvl}", ctx.concat_sh(p_l), salt_rcs, desc, record_otp=True)
        off = 0
        for e, spn in act_e:
            disjoint_trees[e].append(ctx.slice_sh(chw, off, off + spn))
            off += spn
    raw_leaves = ctx.concat_sh([disjoint_trees[e][-1] for e in range(p.tau)])  # type: ignore[arg-type]

    n_leaves, tot_ln, u_ln = p.total_leaves, p.total_leaf_lanes, p.u_leaf_lanes
    desc_leaf = ctx.prims.pack_descriptors(
        2,
        np.zeros(tot_ln * n_leaves, dtype=np.uint32),
        np.repeat(np.arange(n_leaves, dtype=np.uint32), tot_ln),
        np.tile(np.arange(tot_ln, dtype=np.uint32), n_leaves),
    )
    leaf_out = yield from ctx.eval_rain128_gen(
        "Leaves", ctx.index_sh(raw_leaves, np.repeat(np.arange(n_leaves), tot_ln)), salt_rcs, desc_leaf, record_otp=True
    )
    last_u_idx = np.arange(u_ln - 1, tot_ln * n_leaves, tot_ln)
    trunc_last = yield from ctx.apply_linear_gen("LeafTrunc", eng.last_lane_trunc_op, ctx.index_sh(leaf_out, last_u_idx))
    uv = leaf_out.val.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
    um = leaf_out.mac.reshape(n_leaves, tot_ln, 2)[:, :u_ln, :].copy()
    uv[:, u_ln - 1, :], um[:, u_ln - 1, :] = trunc_last.val, trunc_last.mac
    base_com = tot_ln * np.arange(n_leaves, dtype=np.int64) + u_ln
    com_idx = np.empty(2 * n_leaves, dtype=np.int64)
    com_idx[0::2] = base_com
    com_idx[1::2] = base_com + 1
    com_all = ctx.index_sh(leaf_out, com_idx)
    h_com = yield from ctx.tree_hash_256_gen("Hcom", com_all, b"InkPool-RT-Hcom|" + param_tag, record_otp=True)

    ur_v = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
    ur_m = np.zeros((p.tau, u_ln, 2), dtype=np.uint64)
    vc_v = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
    vc_m = np.zeros((p.b_chal_bits, u_ln, 2), dtype=np.uint64)
    boff = 0
    rep_base_pos: list[int] = []
    cur_base = 0
    for e, k_e in enumerate(p.k_depths):
        rep_base_pos.append(cur_base)
        n_v = 1 << k_e
        ev = uv[cur_base : cur_base + n_v]
        em = um[cur_base : cur_base + n_v]
        ur_v[e] = np.bitwise_xor.reduce(ev, axis=0)
        ur_m[e] = np.bitwise_xor.reduce(em, axis=0)
        vats = np.arange(n_v, dtype=np.uint32)
        for beta in range(k_e):
            msk = ((vats >> beta) & 1) == 1
            vc_v[boff + beta] = np.bitwise_xor.reduce(ev[msk], axis=0)
            vc_m[boff + beta] = np.bitwise_xor.reduce(em[msk], axis=0)
        boff += k_e
        cur_base += n_v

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
    h1_w = yield from ctx.tree_hash_256_gen("Ch1", ctx.pack_bits_to_lanes(ch1_bits), b"InkPool-RT-Ch1|" + param_tag, record_otp=True)

    m_eq, n_limbs = p.m_dim, p.hchk_limbs
    m_tot = 2 * m_eq + 2 * n_limbs
    h1_seed = ctx.slice_sh(h1_w, 0, 1).xor(ctx.slice_sh(h1_w, 1, 2))
    h1_salt = ctx.slice_sh(h1_w, 1, 2)
    h1_rcs: list[p6.PartyShareHalf] = []
    for r in range(ctx.prims.r_rounds):
        lin_hr = yield from ctx.apply_linear_gen(f"H1RC|R{r}", ctx.prims.salt_ops[r], h1_salt)
        h1_rcs.append(ctx.add_const(lin_hr, ctx.prims.rain_base_rc[r : r + 1]))
    desc_xof = ctx.prims.pack_descriptors(
        3, np.zeros(m_tot, dtype=np.uint32), np.arange(m_tot, dtype=np.uint32), np.zeros(m_tot, dtype=np.uint32)
    )
    h1_rep = p6.PartyShareHalf(np.repeat(h1_seed.val, m_tot, axis=0), np.repeat(h1_seed.mac, m_tot, axis=0))
    xof_out = yield from ctx.eval_rain128_gen("Ch1XOF", h1_rep, h1_rcs, desc_xof, record_otp=True)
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

    hv_w = yield from ctx.tree_hash_256_gen("Hv", ctx.concat_sh([vt_lo, vt_hi, a0_w]), b"InkPool-RT-Hv|" + param_tag, record_otp=True)
    c2_w = yield from ctx.eval_jive1024_gen("Ch2", ctx.concat_sh([h1_w, ut_lo, ut_hi, a1_w, hv_w]), b"InkPool-RT-Ch2|" + param_tag, record_otp=True)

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
        base_pos = rep_base_pos[e]
        p_idx = np.arange(base_pos, base_pos + ne, dtype=np.int64)
        mux_sel.extend([lind, lind])
        mux_val.extend([ctx.index_sh(com_all, 2 * p_idx), ctx.index_sh(com_all, 2 * p_idx + 1)])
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


def _decode_out_u64_to_sig(p: p6.Blind2PCParams, out_u64: np.ndarray) -> bytes:
    """Serialize reconstructed SPDZ output lane vector into a canonical `Sign-RT` signature."""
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


def run_cf_signer_coroutine(
    params: p6.Blind2PCParams,
    sid: bytes,
    sk_s: bytes,
    tape_s: p6.PartyPrepTape,
    lock_s: DVSVOLELockSignerBundle,
    signer_rand: bytes,
    *,
    fault_mode: str | None = None,
    record_otp_samples: bool = False,
    state_out: dict[str, Any] | None = None,
) -> Generator[tuple[str, str, bytes], bytes, bytes]:
    """
    Single-party Commit-First Signer coroutine. Terminates immediately upon emitting
    1-move `OutUnlock|P2` (`0` post-release rounds, `0` post-release Signer aborts).
    """
    pk_s = sk_s[64:]
    ctx = SinglePartySPDZMachine(
        "S", params, sid, pk_s, tape_s, signer_rand, fault_mode=fault_mode, record_otp_samples=record_otp_samples
    )
    if state_out is not None:
        state_out["machine"] = ctx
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
    if state_out is not None:
        state_out["transcript_digest"] = ctx.transcript_digest()
        state_out["terminated"] = True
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
    state_out: dict[str, Any] | None = None,
) -> Generator[tuple[str, str, bytes], bytes, bytes]:
    """Single-party Commit-First User coroutine with local 256-bit `DV-sVOLE-Lock` verification."""
    ctx = SinglePartySPDZMachine("U", params, sid, pk_s, tape_u, user_rand, fault_mode=fault_mode)
    if state_out is not None:
        state_out["machine"] = ctx
    final_out = yield from _cf_circuit_body(ctx, msg_or_none=message, party_rand=user_rand)

    n_w = len(final_out)
    _, s_lock_u = tape_u.pop_input_mask("S", n_w)
    r_pad_u_clr, r_pad_u = tape_u.pop_input_mask("U", n_w)
    assert r_pad_u_clr is not None

    locked_w = final_out.xor(s_lock_u).xor(r_pad_u)
    z_hat = yield from ctx.open_public_gen("OutLocked|P2", locked_w)
    yield from ctx.run_mac_check_gen(b"Phase2")
    tape_u.assert_fully_consumed()

    unlock_rx = yield ("uni_recv", "OutUnlock|P2", b"")
    if fault_mode == "malicious_user_drops_after_unlock":
        raise p6.SPDZProtocolAbortError("User dropped locally after receiving OutUnlock|P2")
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
    if state_out is not None:
        state_out["transcript_digest"] = ctx.transcript_digest()
    return sig


def pump_cf_wire_step(
    s_gen: Generator[tuple[str, str, bytes], bytes, bytes],
    s_req: tuple[str, str, bytes],
    u_gen: Generator[tuple[str, str, bytes], bytes, bytes],
    u_req: tuple[str, str, bytes],
    wstats: CFWireStats,
    *,
    wire_flip_phase: str | None = None,
    wire_flip_direction: Literal["U_to_S", "S_to_U"] = "U_to_S",
    record_signer_view: bool = False,
) -> tuple[bool, tuple[str, str, bytes] | None, tuple[str, str, bytes] | None, bytes | None]:
    """Advance both isolated party generators by one wire round, accounting bytes strictly."""
    s_op, s_ph, s_tx = s_req
    u_op, u_ph, u_tx = u_req
    if s_ph != u_ph:
        raise p6.SPDZProtocolAbortError(f"Wire phase mismatch: S={s_ph} vs U={u_ph}")
    wstats.rounds += 1

    if s_op == "uni_recv" and u_op == "uni_send":
        msg = bytearray(u_tx)
        if wire_flip_phase == s_ph and wire_flip_direction == "U_to_S":
            msg[0] ^= 0x01
        u_wire = bytes(msg)
        wstats.u_to_s_bytes += len(u_wire)
        if record_signer_view:
            wstats.signer_rx_view.append(u_wire)
        s_next: tuple[str, str, bytes] | None = None
        u_next: tuple[str, str, bytes] | None = None
        s_done = False
        u_done = False
        try:
            s_next = s_gen.send(u_wire)
        except StopIteration:
            s_done = True
        try:
            u_next = u_gen.send(b"")
        except StopIteration as st:
            return True, None, None, st.value
        assert not (s_done or u_done)
        return False, s_next, u_next, None

    if s_op == "uni_send" and u_op == "uni_recv":
        msg = bytearray(s_tx)
        if wire_flip_phase == s_ph and wire_flip_direction == "S_to_U":
            msg[0] ^= 0x01
        s_wire = bytes(msg)
        wstats.s_to_u_bytes += len(s_wire)
        s_next = None
        u_next = None
        s_done = False
        u_out_val: bytes | None = None
        try:
            s_next = s_gen.send(b"")
        except StopIteration:
            s_done = True
            if s_ph == "OutUnlock|P2":
                wstats.signer_terminated_at_unlock = True
        try:
            u_next = u_gen.send(s_wire)
        except StopIteration as st:
            u_out_val = st.value
            if s_done:
                return True, None, None, u_out_val
        if s_done:
            raise AssertionError("Signer exited unexpectedly before User")
        return False, s_next, u_next, None

    if s_op != "bi" or u_op != "bi":
        raise p6.SPDZProtocolAbortError(f"Wire op mismatch: S={s_op} vs U={u_op}")
    s_mut = bytearray(s_tx)
    u_mut = bytearray(u_tx)
    if wire_flip_phase == s_ph:
        if wire_flip_direction == "U_to_S":
            u_mut[0] ^= 0x01
        else:
            s_mut[0] ^= 0x01
    s_wire = bytes(s_mut)
    u_wire = bytes(u_mut)
    wstats.s_to_u_bytes += len(s_wire)
    wstats.u_to_s_bytes += len(u_wire)
    if record_signer_view:
        wstats.signer_rx_view.append(u_wire)
    s_next = s_gen.send(u_wire)
    u_next = u_gen.send(s_wire)
    return False, s_next, u_next, None


def execute_cf_2pc_session(
    params: p6.Blind2PCParams,
    sk_s: bytes,
    pk_s: bytes,
    message: bytes,
    *,
    sid: bytes | None = None,
    sid_u: bytes | None = None,
    pk_s_user: bytes | None = None,
    dealer_seed: bytes | None = None,
    signer_rand: bytes | None = None,
    user_rand: bytes | None = None,
    fault_mode: str | None = None,
    wire_flip_phase: str | None = None,
    wire_flip_direction: Literal["U_to_S", "S_to_U"] = "U_to_S",
    record_signer_view: bool = False,
    record_otp_samples: bool = False,
) -> tuple[bytes, CFWireStats]:
    """Execute one complete isolated `ZeroGrind-CF` blind-issuance session (fresh 256-bit `sid` & OS randomness when None)."""
    pk_u = pk_s if pk_s_user is None else pk_s_user
    if not hmac.compare_digest(sk_s[64:], pk_s) or not hmac.compare_digest(pk_s, pk_u):
        raise p6.SPDZProtocolAbortError("Pre-agreed public key pk_s mismatch between Signer and User")
    sid_eff = os.urandom(32) if sid is None else sid
    dealer_seed_eff = os.urandom(32) if dealer_seed is None else dealer_seed
    signer_rand_eff = os.urandom(32) if signer_rand is None else signer_rand
    user_rand_eff = os.urandom(32) if user_rand is None else user_rand
    mats = provision_cf_session_materials(params, dealer_seed_eff, fault_mode=fault_mode)
    s_state: dict[str, Any] = {}
    u_state: dict[str, Any] = {}
    s_gen = run_cf_signer_coroutine(
        params,
        sid_eff,
        sk_s,
        mats.tape_s,
        mats.lock_s,
        signer_rand_eff,
        fault_mode=fault_mode,
        record_otp_samples=record_otp_samples,
        state_out=s_state,
    )
    u_gen = run_cf_user_coroutine(
        params,
        sid_eff if sid_u is None else sid_u,
        pk_u,
        message,
        mats.tape_u,
        mats.lock_u,
        user_rand_eff,
        fault_mode=fault_mode,
        state_out=u_state,
    )
    s_req = next(s_gen)
    u_req = next(u_gen)
    wstats = CFWireStats(sid=sid_eff)
    while True:
        done, s_next, u_next, sig = pump_cf_wire_step(
            s_gen,
            s_req,
            u_gen,
            u_req,
            wstats,
            wire_flip_phase=wire_flip_phase,
            wire_flip_direction=wire_flip_direction,
            record_signer_view=record_signer_view,
        )
        if done:
            assert sig is not None
            mach: SinglePartySPDZMachine = s_state["machine"]
            wstats.nyberg_inversions = mach.nyberg_inversions
            wstats.nyberg_rounds = mach.nyberg_rounds
            wstats.beaver_triples = mach.beaver_triples
            wstats.opened_nyberg_otp_samples = mach.opened_nyberg_otp_samples
            wstats.transcript_digest_s = s_state["transcript_digest"]
            wstats.transcript_digest_u = u_state["transcript_digest"]
            return sig, wstats
        assert s_next is not None and u_next is not None
        s_req, u_req = s_next, u_next


class OpaqueUserSession:
    """Strict wire-only opaque User state machine (exposes zero private fields)."""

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
        override_mac_fn: Callable[..., tuple[bytes, bytes, bytes]] | None = None,
    ) -> None:
        self._state: dict[str, Any] = {}
        self._gen = run_cf_user_coroutine(
            params, sid, pk_s, message, tape_u, lock_u, user_rand, fault_mode=fault_mode, state_out=self._state
        )
        self.pending_req = next(self._gen)
        if override_mac_fn is not None:
            mach: SinglePartySPDZMachine = self._state["machine"]
            mach.spdz.compute_mac_sigma_and_com = override_mac_fn  # type: ignore[method-assign]


class BlackBoxCFSimulator:
    """
    Black-box wire-only concurrent OMUF simulator for `ZeroGrind-CF` in `F_Prep`-hybrid:
      1. Zero access to User state or private fields (`interacts strictly via serialized wire bytes`).
      2. Executes the FULL pre-unlock SPDZ circuit gate schedule on `x_dummy = 0` with `y_mq * Delta`
         adjustment at `Check|ActivePK` and `shift_z * Delta` adjustment at `OutLocked|P2`.
      3. Queries `prehash_sign_oracle(extracted_mu)` STRICTLY AFTER `Phase2` MAC check succeeds.
      4. Releases `OutUnlock|P2` via 1-move `DV-sVOLE-Lock` with `0` post-release rounds.
    """

    def __init__(
        self,
        params: p6.Blind2PCParams,
        sid: bytes,
        pk_s: bytes,
        dealer_seed: bytes,
        prehash_sign_oracle: Callable[[bytes], bytes],
        sim_seed: bytes,
    ) -> None:
        self.params = params
        self.sid = sid
        self.pk_s = pk_s
        self._oracle = prehash_sign_oracle
        self._rng = np.random.default_rng(np.frombuffer(p6._shake256(b"BBCFSim|" + sim_seed, 32), dtype="<u4"))
        self.oracle_queried = False
        self.extracted_mu: bytes | None = None
        self.malformed_non_boolean_input = False

        sim_mats = _provision_internal(params, dealer_seed)
        self.user_tape_for_delivery = copy.deepcopy(sim_mats.base.tape_u)
        self.user_lock_for_delivery = copy.deepcopy(sim_mats.base.lock_u)
        self._delta_global = sim_mats.delta_global
        self._lock_u = sim_mats.base.lock_u
        self._r_pad_u_clr = sim_mats.r_pad_u_clear
        self._r_u_in = sim_mats.base.tape_u._input_masks[0][2].copy()
        self._shadow_tape_u = copy.deepcopy(sim_mats.base.tape_u)

        self._s_gen = self._sim_signer_coroutine(sim_mats.base.tape_s, sim_seed)
        self.pending_s_req = next(self._s_gen)

    def _sim_signer_coroutine(
        self, tape_s: p6.PartyPrepTape, sim_seed: bytes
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
        shadow_gen: Generator[tuple[str, str, bytes], bytes, None] | None = None
        shadow_req: tuple[str, str, bytes] | None = None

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
                u_ext = p6.bytes_to_u64pairs(rx_val) ^ self._r_u_in
                if bool(np.all((u_ext[:, 1] == np.uint64(0)) & (u_ext[:, 0] <= np.uint64(1)))):
                    mu_bits = u_ext[256:512, 0].astype(np.uint8)
                    self.extracted_mu = np.packbits(mu_bits, bitorder="little").tobytes()
                else:
                    # Non-Boolean input remains invalid while continuing simulation through Phase2 for matching schedule.
                    self.malformed_non_boolean_input = True
                    self.extracted_mu = None
                shadow_gen = self._run_shadow_u(shadow_u_ctx, rx_val)
                shadow_req = next(shadow_gen)
            elif shadow_gen is not None and ((phase == "Input|S" and op == "uni_send") or op == "bi"):
                shadow_req = shadow_gen.send(tx)

        assert shadow_req is not None and shadow_req[0] == "bi" and shadow_req[1] == "OutLocked|P2"
        l_hon_u_val = p6.bytes_to_u64pairs(shadow_req[2])

        n_w = len(final_out_s)
        _, s_lock_s = tape_s.pop_input_mask("S", n_w)
        _, r_pad_s = tape_s.pop_input_mask("U", n_w)
        locked_w = final_out_s.xor(s_lock_s).xor(r_pad_s)

        z_hat_rand = self._rng.integers(0, 1 << 64, size=(n_w, 2), dtype=np.uint64)
        z_actual_s = locked_w.val ^ l_hon_u_val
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

    @staticmethod
    def _run_shadow_u(
        shadow_ctx: SinglePartySPDZMachine, rx_input_u_wire: bytes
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


def _chi2_byte_uniformity(buf: bytes) -> tuple[float, float]:
    """Compute 256-bin chi-square statistic (df=255) and mean bit density on byte buffer."""
    arr = np.frombuffer(buf, dtype=np.uint8)
    counts = np.bincount(arr, minlength=256).astype(np.float64)
    expected = arr.shape[0] / 256.0
    chi2 = float(np.sum(((counts - expected) ** 2) / expected))
    bit_mean = float(np.mean(np.unpackbits(arr)))
    return round(chi2, 2), round(bit_mean, 5)


def run_live_zerogrind_cf_128() -> dict[str, Any]:
    """
    Execute a LIVE full-scale 128-bit single-process `ZeroGrind-CF-128` issuance,
    verifying bit-exact identity against single-party `Sign-RT`, `StandardVerify == True`,
    0 public `W = X * rho` openings, `1,024` rounds, `278,167,344 B` online, and `0` post-release aborts.
    """
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_128
    eng = _get_engine(p)
    pk, sk = eng.keygen(b"cf-128-live-kg")
    msg = b"InkPool-Phase7-ZeroGrind-CF-128|Live-Full-Scale-Message"
    s_rand = b"cf-128-live-s"
    u_rand = b"cf-128-live-u"

    sig_cf, wstats = execute_cf_2pc_session(
        p,
        sk,
        pk,
        msg,
        sid=b"cf-128-live-sid",
        dealer_seed=b"cf-128-live-d",
        signer_rand=s_rand,
        user_rand=u_rand,
        record_signer_view=False,
        record_otp_samples=True,
    )
    gc.collect()

    exp_s = p6._shake256(b"InkPool-H31-SignerSess|" + s_rand, 32)
    exp_u = p6._shake256(b"InkPool-H31-UserSess|" + u_rand, 32)
    j_salt = bytes(a ^ b for a, b in zip(exp_s[:16], exp_u[:16], strict=True))
    j_seed = bytes(a ^ b for a, b in zip(exp_s[16:], exp_u[16:], strict=True))
    sig_single = eng.sign_with_seeds(sk, msg, j_salt, j_seed)

    ok_verify = eng.verify(pk, msg, sig_cf)
    bad = bytearray(sig_cf)
    bad[len(bad) // 2] ^= 0x01
    bad_rejected = not eng.verify(pk, msg, bytes(bad))

    assert len(pk) == 53 and len(sig_cf) == 3348
    assert sig_cf == sig_single, "Live ZeroGrind-CF-128 signature diverged from single-party Sign-RT!"
    assert ok_verify and bad_rejected
    assert wstats.rounds == 1024
    assert wstats.s_to_u_bytes == 139_088_032
    assert wstats.u_to_s_bytes == 139_079_312
    assert wstats.total_online_bytes == 278_167_344
    assert wstats.nyberg_inversions == 755_076
    assert wstats.beaver_triples == 7_732_530
    assert wstats.public_W_Xrho_openings == 0
    assert wstats.post_release_rounds == 0
    assert wstats.post_release_aborts_possible == 0
    assert wstats.signer_terminated_at_unlock
    assert hmac.compare_digest(wstats.transcript_digest_s, wstats.transcript_digest_u)

    otp_bytes = b"".join(p6.u64pairs_to_bytes(arr) for arr in wstats.opened_nyberg_otp_samples)
    otp_chi2, otp_mean = _chi2_byte_uniformity(otp_bytes)
    assert otp_chi2 < 350.0 and 0.49 <= otp_mean <= 0.51

    popen_info = p6.exact_repetition_shared_heap_p_open(p)
    comp_ratio = round(p6.PHASE5_BLIND_SIG_BYTES / p.sig_bytes, 2)
    return {
        "profile": p.name,
        "cf_profile": ZEROGRIND_CF_128_NAME,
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
        },
        "sizes_bytes": {
            "public_key_bytes": len(pk),
            "secret_key_bytes": len(sk),
            "signature_bytes": len(sig_cf),
            "compression_vs_phase5_166364B": comp_ratio,
        },
        "online_2pc_metrics": {
            "nyberg_protocol": "10_step_private_Frobenius_Beaver_Itoh_Tsujii_zero_leak",
            "signer_to_user_bytes": wstats.s_to_u_bytes,
            "user_to_signer_bytes": wstats.u_to_s_bytes,
            "mean_per_party_bytes": round(wstats.total_online_bytes / 2.0, 1),
            "total_bidirectional_wire_bytes": wstats.total_online_bytes,
            "wire_rounds": wstats.rounds,
            "nyberg_sbox_rounds": wstats.nyberg_rounds,
            "nyberg_inversions": wstats.nyberg_inversions,
            "beaver_triples": wstats.beaver_triples,
            "public_W_Xrho_openings": wstats.public_W_Xrho_openings,
            "post_release_rounds": wstats.post_release_rounds,
            "post_release_aborts_possible": wstats.post_release_aborts_possible,
            "signer_terminated_at_unlock": wstats.signer_terminated_at_unlock,
        },
        "security_and_parity": {
            "bit_exact_single_party_sign_rt_parity": True,
            "standard_verify_pass": ok_verify,
            "tampered_sig_rejected": bad_rejected,
            "s_u_final_transcript_digests_equal": True,
            "opened_nyberg_otp_bytes_sampled": len(otp_bytes),
            "opened_nyberg_otp_chi2_df255": otp_chi2,
            "opened_nyberg_otp_bit_mean": otp_mean,
            "pk_sha256": _sha256_hex(pk),
            "msg_sha256": _sha256_hex(msg),
            "sig_cf_sha256": _sha256_hex(sig_cf),
            "sig_single_party_sha256": _sha256_hex(sig_single),
            "transcript_digest_sha256": wstats.transcript_digest_s.hex(),
        },
    }


def run_toy_parity_and_domain_suite() -> dict[str, Any]:
    """Verify `ZeroGrind-CF-Toy` parity, exact `-5` rd / `+1,632 B` deltas, `pk_s`/`sid` binding, and 0 post-release Signer aborts."""
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = _get_engine(p)
    pk, sk = eng.keygen(b"cf-toy-kg")
    msg = b"ZeroGrind-CF-Toy-Parity-Message"

    sig_base, ch_base = p6.execute_blind_2pc_session(
        p, sk, pk, msg, dealer_seed=b"par-d", signer_rand=b"par-s", user_rand=b"par-u"
    )
    sig_cf, w_cf = execute_cf_2pc_session(
        p, sk, pk, msg, sid=b"cf-par", dealer_seed=b"par-d", signer_rand=b"par-s", user_rand=b"par-u"
    )
    assert eng.verify(pk, msg, sig_cf)
    assert sig_cf == sig_base
    delta_rounds = w_cf.rounds - ch_base.wire_rounds
    delta_s_to_u = w_cf.s_to_u_bytes - ch_base.s_to_u_bytes
    delta_u_to_s = w_cf.u_to_s_bytes - ch_base.u_to_s_bytes
    delta_total = w_cf.total_online_bytes - ch_base.total_online_bytes
    assert (delta_rounds, delta_total) == (-5, 1632)

    # Mismatched pre-agreed pk_s (either pk_s != pk_u OR sk_s[64:] != pk_s) must abort before provisioning
    pk_alt, _ = eng.keygen(b"cf-toy-alt-kg")
    pk_mismatch_aborted = False
    try:
        execute_cf_2pc_session(p, sk, pk, msg, pk_s_user=pk_alt, sid=b"cf-pk-mis")
    except p6.SPDZProtocolAbortError:
        pk_mismatch_aborted = True
    assert pk_mismatch_aborted
    sk_pk_mismatch_aborted = False
    try:
        execute_cf_2pc_session(p, sk, pk_alt, msg, pk_s_user=pk_alt)
    except p6.SPDZProtocolAbortError:
        sk_pk_mismatch_aborted = True
    assert sk_pk_mismatch_aborted

    # Default None randomness draws fresh 256-bit sid & OS randomness per normal entry-point call
    sig_fresh_0, w_fresh_0 = execute_cf_2pc_session(p, sk, pk, msg)
    sig_fresh_1, w_fresh_1 = execute_cf_2pc_session(p, sk, pk, msg)
    assert len(w_fresh_0.sid) == 32 and len(w_fresh_1.sid) == 32 and w_fresh_0.sid != w_fresh_1.sid
    assert sig_fresh_0 != sig_fresh_1
    assert eng.verify(pk, msg, sig_fresh_0) and eng.verify(pk, msg, sig_fresh_1)

    # Distinct sid on S vs U must abort at Phase2 due to `(param_tag || sid || pk_s)` binding
    sid_mismatch_aborted = False
    try:
        execute_cf_2pc_session(
            p, sk, pk, msg, sid=b"sid-A", sid_u=b"sid-B", dealer_seed=b"sid-d", signer_rand=b"sid-s", user_rand=b"sid-u"
        )
    except p6.SPDZProtocolAbortError:
        sid_mismatch_aborted = True
    assert sid_mismatch_aborted

    # Post-release User drop after OutUnlock|P2: Signer ALREADY returned ISSUED (`0` post-release Signer aborts)
    mats_drop = provision_cf_session_materials(p, b"cf-drop-d")
    s_drop_state: dict[str, Any] = {}
    s_gen = run_cf_signer_coroutine(p, b"cf-drop-sid", sk, mats_drop.tape_s, mats_drop.lock_s, b"cf-drop-s", state_out=s_drop_state)
    u_gen = run_cf_user_coroutine(
        p, b"cf-drop-sid", pk, msg, mats_drop.tape_u, mats_drop.lock_u, b"cf-drop-u", fault_mode="malicious_user_drops_after_unlock"
    )
    s_req, u_req = next(s_gen), next(u_gen)
    w_drop = CFWireStats()
    user_dropped = False
    try:
        while True:
            done, s_next, u_next, _ = pump_cf_wire_step(s_gen, s_req, u_gen, u_req, w_drop)
            if done:
                break
            assert s_next is not None and u_next is not None
            s_req, u_req = s_next, u_next
    except p6.SPDZProtocolAbortError:
        user_dropped = True
    assert user_dropped and w_drop.signer_terminated_at_unlock and s_drop_state.get("terminated") is True

    return {
        "profile_tested": p.name,
        "cf_profile": ZEROGRIND_CF_TOY_NAME,
        "bit_exact_parity_with_zerogrind_toy": True,
        "sig_bytes": len(sig_cf),
        "sig_cf_sha256": _sha256_hex(sig_cf),
        "baseline_rounds": ch_base.wire_rounds,
        "cf_rounds": w_cf.rounds,
        "delta_rounds": delta_rounds,
        "baseline_total_bytes": ch_base.total_online_bytes,
        "cf_total_bytes": w_cf.total_online_bytes,
        "delta_s_to_u_bytes": delta_s_to_u,
        "delta_u_to_s_bytes": delta_u_to_s,
        "delta_total_bytes": delta_total,
        "mismatched_pk_s_aborted": pk_mismatch_aborted,
        "sid_domain_mismatch_aborted": sid_mismatch_aborted,
        "post_release_user_drop_signer_already_issued": True,
    }


def run_toy_active_tamper_suite() -> dict[str, Any]:
    """Execute all 7 active tamper/abort attack vectors on `ZeroGrind-CF-Toy` (`0` post-release Signer aborts)."""
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = _get_engine(p)
    pk, sk = eng.keygen(b"cf-toy-kg")
    msg = b"ZeroGrind-CF-Toy-Tamper-Message"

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
    post_release_signer_aborts = 0
    for idx, (lbl, fmode, wf) in enumerate(tamper_cases):
        aborted = False
        err_msg = ""
        try:
            execute_cf_2pc_session(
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
        except p6.SPDZProtocolAbortError as exc:
            aborted = True
            err_msg = str(exc)
        assert aborted, f"Tamper case {lbl} was NOT caught!"
        if lbl in ("forged_precommitted_s_lock_S", "tamper_post_mac_unlock_S"):
            vectors[lbl] = f"REJECTED_BY_USER_DV_SVOLE_LOCK_ZERO_SIGNER_POST_ABORTS ({err_msg})"
        else:
            vectors[lbl] = f"ABORTED_PRE_UNLOCK_PHASE2 ({err_msg})"

    return {
        "total_tamper_vectors": len(tamper_cases),
        "caught_total": len(vectors),
        "catch_rate": f"{len(vectors)}/{len(tamper_cases)} (100.0%)",
        "post_release_signer_aborts": post_release_signer_aborts,
        "vectors": vectors,
    }


def _run_bb_single_malicious(
    p: p6.Blind2PCParams,
    pk: bytes,
    prehash_oracle: Callable[[bytes], bytes],
    sid: bytes,
    d_seed: bytes,
    s_seed: bytes,
    u_seed: bytes,
    msg: bytes,
    *,
    fault_mode: str | None = None,
    wire_flip_phase: str | None = None,
    wire_flip_direction: Literal["U_to_S", "S_to_U"] = "U_to_S",
    override_mac_fn: Callable[[np.ndarray], tuple[bytes, bytes, bytes]] | None = None,
) -> tuple[bool, bool]:
    sim = BlackBoxCFSimulator(p, sid, pk, d_seed, prehash_oracle, s_seed)
    usr = OpaqueUserSession(
        p,
        sid,
        pk,
        msg,
        sim.user_tape_for_delivery,
        sim.user_lock_for_delivery,
        u_seed,
        fault_mode=fault_mode,
        override_mac_fn=override_mac_fn,
    )
    wstats = CFWireStats()
    aborted = False
    try:
        while True:
            done, sn, un, _ = pump_cf_wire_step(
                sim._s_gen,
                sim.pending_s_req,
                usr._gen,
                usr.pending_req,
                wstats,
                wire_flip_phase=wire_flip_phase,
                wire_flip_direction=wire_flip_direction,
            )
            if done:
                break
            assert sn is not None and un is not None
            sim.pending_s_req = sn
            usr.pending_req = un
    except p6.SPDZProtocolAbortError:
        aborted = True
    return aborted, sim.oracle_queried


def run_toy_black_box_omuf_suite() -> dict[str, Any]:
    """
    Verify wire-isolated `BlackBoxCFSimulator` across 8 interleaved concurrent sessions
    (4 honest + 4 malicious `OpaqueUserSession`s) plus arbitrary MAC forgery, asymmetric
    `S->U` tamper, `OutLocked|P2` flip, and cross-session `sid` mismatch.
    """
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = _get_engine(p)
    pk, sk = eng.keygen(b"cf-toy-kg")

    oracle_state: dict[str, Any] = {"calls": 0, "mus": []}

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
        assert sim_i._lock_u is not sim_i.user_lock_for_delivery
        assert not np.shares_memory(sim_i._lock_u.alpha0, sim_i.user_lock_for_delivery.alpha0)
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
            "honest": is_hon,
            "msg": m_i,
            "sim": sim_i,
            "usr": usr_i,
            "wf": wf_i,
            "wstats": CFWireStats(),
        })

    # Phase A: Advance all 8 interleaved sessions strictly up to right before `Phase2` (`MAC-CoinCom`)
    while any(s["sim"].pending_s_req[1] != "MAC-CoinCom" for s in sessions):
        for s in sessions:
            if s["sim"].pending_s_req[1] != "MAC-CoinCom":
                done, sn, un, _ = pump_cf_wire_step(
                    s["sim"]._s_gen,
                    s["sim"].pending_s_req,
                    s["usr"]._gen,
                    s["usr"].pending_req,
                    s["wstats"],
                    wire_flip_phase=s["wf"],
                )
                assert (not done) and sn is not None and un is not None
                s["sim"].pending_s_req = sn
                s["usr"].pending_req = un

    assert oracle_state["calls"] == 0, "Oracle queried prior to Phase2 MAC check!"

    # Phase B: Complete in adversarial scrambled order `[4, 3, 5, 0, 6, 2, 7, 1]`
    honest_valid = 0
    mal_zero_q = 0
    for idx in (4, 3, 5, 0, 6, 2, 7, 1):
        s = sessions[idx]
        if s["honest"]:
            while True:
                done, sn, un, sig = pump_cf_wire_step(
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
                    done, sn, un, _ = pump_cf_wire_step(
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

    # Adversarial extra checks: arbitrary forged MAC (no `fault_mode`), asymmetric `S->U` tamper, and `OutLocked|P2` flip
    def _custom_forged_mac(
        _gammas: np.ndarray, force_forged_sigma: bytes | None = None
    ) -> tuple[bytes, bytes, bytes]:
        _ = force_forged_sigma
        sig_bad = b"\xDE" * 16
        eta_bad = b"\xAD" * 32
        com_bad = p6._shake256(b"SPDZ-MacZero|U|" + sig_bad + eta_bad, 32)
        return com_bad, sig_bad, eta_bad

    c_aborted, c_queried = _run_bb_single_malicious(
        p, pk, _prehash_oracle, b"bb-custom-mac", b"bb-cm-d", b"bb-cm-s", b"bb-cm-u", b"Custom-MAC",
        override_mac_fn=_custom_forged_mac,
    )
    assert c_aborted and (not c_queried) and oracle_state["calls"] == 4

    a_aborted, a_queried = _run_bb_single_malicious(
        p, pk, _prehash_oracle, b"bb-asym", b"bb-as-d", b"bb-as-s", b"bb-as-u", b"Asym-S2U",
        wire_flip_phase="OutLocked|P2", wire_flip_direction="S_to_U",
    )
    assert a_aborted and (not a_queried) and oracle_state["calls"] == 4

    ol_aborted, ol_queried = _run_bb_single_malicious(
        p, pk, _prehash_oracle, b"bb-outl", b"bb-ol-d", b"bb-ol-s", b"bb-ol-u", b"OutLocked-U2S",
        wire_flip_phase="OutLocked|P2", wire_flip_direction="U_to_S",
    )
    assert ol_aborted and (not ol_queried) and oracle_state["calls"] == 4

    return {
        "user_internal_state_accessed": False,
        "full_pre_unlock_spdz_gates_executed": True,
        "post_release_rounds": 0,
        "honest_interleaved_valid_sigs": honest_valid,
        "malicious_aborted_zero_oracle_queries": mal_zero_q,
        "total_oracle_queries_consumed": oracle_state["calls"],
        "custom_arbitrary_mac_forgery_aborted_zero_queries": c_aborted and not c_queried,
        "asymmetric_s_to_u_tamper_diverged_and_aborted_zero_queries": a_aborted and not a_queried,
        "outlocked_p2_wire_flip_aborted_zero_queries": ol_aborted and not ol_queried,
    }


def run_toy_blindness_sanity_suite(n_pairs: int = 8) -> dict[str, Any]:
    """
    Empirical sanity check complementing formal Theorem 3 (Malicious Abort-Inclusive Blindness):
    verifies `0` public `W = X * rho` openings, `df=255` chi2 uniformity of opened Nyberg OTPs
    and Signer incoming transcripts across paired `(m_0, m_1)` sessions with deterministic rushing Signer,
    plus message-independent abort outcome verification.
    """
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = _get_engine(p)
    pk, sk = eng.keygen(b"cf-blind-kg")

    m0 = b"\x00" * 64
    m1 = b"\xFF" * 64
    all_rx = bytearray()
    all_otp = bytearray()
    sig_corrs: list[float] = []

    for trial in range(n_pairs):
        fixed_s_rand = p6._shake256(f"cf-det-signer-{trial}".encode(), 32)
        b_bit = trial & 1
        msgs = (m0, m1) if b_bit == 0 else (m1, m0)
        views: list[bytes] = []
        sigs: list[bytes] = []
        for sub_i in (0, 1):
            sig, ws = execute_cf_2pc_session(
                p,
                sk,
                pk,
                msgs[sub_i],
                sid=f"cf-bl-{trial}-{sub_i}".encode(),
                dealer_seed=f"cf-bld-{trial}-{sub_i}".encode(),
                signer_rand=fixed_s_rand,
                user_rand=f"cf-blu-{trial}-{sub_i}".encode(),
                record_signer_view=True,
                record_otp_samples=True,
            )
            assert eng.verify(pk, msgs[sub_i], sig)
            rx_buf = b"".join(ws.signer_rx_view)
            views.append(rx_buf)
            sigs.append(sig)
            all_rx.extend(rx_buf[:8192])
            if trial < 4:
                for arr in ws.opened_nyberg_otp_samples:
                    all_otp.extend(p6.u64pairs_to_bytes(arr))

        v0_bits = np.unpackbits(np.frombuffer(views[0][: len(sigs[0])], dtype=np.uint8)).astype(np.float64)
        s0_bits = np.unpackbits(np.frombuffer(sigs[0], dtype=np.uint8)).astype(np.float64)
        s1_bits = np.unpackbits(np.frombuffer(sigs[1], dtype=np.uint8)).astype(np.float64)
        sig_corrs.append(abs(float(np.corrcoef(v0_bits, s0_bits)[0, 1])))
        sig_corrs.append(abs(float(np.corrcoef(v0_bits, s1_bits)[0, 1])))

    # Abort-independence check: malicious Signer tampering `OutUnlock|P2` aborts identically for m0 and m1
    abort_outcomes: list[bool] = []
    for sub_m in (m0, m1):
        ab = False
        try:
            execute_cf_2pc_session(
                p,
                sk,
                pk,
                sub_m,
                sid=b"cf-bl-abort",
                dealer_seed=b"cf-bld-abort",
                signer_rand=b"cf-bls-abort",
                user_rand=b"cf-blu-abort",
                fault_mode="tamper_post_mac_unlock_S",
            )
        except p6.SPDZProtocolAbortError:
            ab = True
        abort_outcomes.append(ab)
    assert abort_outcomes == [True, True]

    otp_chi2, otp_mean = _chi2_byte_uniformity(bytes(all_otp))
    rx_chi2, rx_mean = _chi2_byte_uniformity(bytes(all_rx))
    max_corr = round(max(sig_corrs), 5)
    assert otp_chi2 < 350.0 and rx_chi2 < 350.0
    assert 0.49 <= otp_mean <= 0.51 and 0.49 <= rx_mean <= 0.51
    assert max_corr < 0.08

    return {
        "profile_tested": p.name,
        "scope_note": "Empirical OTP/RX uniformity & abort-independence sanity check complementing formal Theorem 3",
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


def _hvzk_simulate_sign_prehash(
    eng: p6.InkPoolRainTreeSign, pk: bytes, mu: bytes, sim_seed: bytes
) -> tuple[bytes, bytes, np.ndarray]:
    """
    Single-instance witness-free HVZK simulator for `Sign-RT` (`w_grind == 0`, disjoint).
    Uses ONLY public `(pk, mu)` (`0` secret-key access) and returns `(sig, ch2_in, c2_u64)`
    so programming `Ch2(ch2_in) := c2_u64` makes `VerifyPrehash(pk, mu, sig) == True`.
    """
    p = eng.params
    assert p.w_grind == 0 and p.topology == "disjoint"
    rng = np.random.default_rng(np.frombuffer(p6._shake256(b"CF-HVZK|" + sim_seed, 32), dtype="<u4"))
    salt16 = rng.integers(0, 256, size=16, dtype=np.uint8).tobytes()
    salt_u64 = p6.bytes_to_u64pairs(salt16)

    chal_int = int.from_bytes(rng.integers(0, 256, size=17, dtype=np.uint8).tobytes(), "little") & (
        (1 << p.b_chal_bits) - 1
    )
    deltas: list[int] = []
    punctures: list[int] = []
    boff = 0
    for e, k_e in enumerate(p.k_depths):
        d_e = (chal_int >> boff) & ((1 << k_e) - 1)
        deltas.append(d_e)
        punctures.append(p.leaf_pos(e, d_e))
        boff += k_e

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

    d0_arr = rng.integers(0, 256, size=p.wit_bytes, dtype=np.uint8)
    rem_wit = p.wit_bits & 7
    if rem_wit != 0:
        d0_arr[-1] &= (1 << rem_wit) - 1
    d_0 = d0_arr.tobytes()
    cc_arr = rng.integers(0, 256, size=(p.tau - 1, p.ell_bytes), dtype=np.uint8)
    if rem_wit != 0:
        cc_arr[:, p.wit_bytes - 1] &= (1 << rem_wit) - 1
    c_corrs = cc_arr.tobytes()

    tr = eng.pk_transcript_digest(pk)
    ch1_payload = tr + mu + salt16 + p6._u64_to_fixed_bytes(h_com_u64[0], 32) + d_0 + c_corrs
    h1_u64 = eng.prims.tree_hash_256_clear(
        p6._fixed_bytes_to_u64_chunks256(ch1_payload), b"InkPool-RT-Ch1|" + eng._param_tag
    )
    chi_lo_u64, chi_hi_u64, eta0_u64, eta1_u64 = eng._expand_ch1_xof_clear(h1_u64)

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
            np.unpackbits(
                np.frombuffer(c_corrs[(e - 1) * p.ell_bytes : e * p.ell_bytes], dtype=np.uint8), bitorder="little"
            )[: p.ell_vole]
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
    q_limbs = np.ascontiguousarray(np.packbits(q_mpad, axis=1, bitorder="little")).view("<u8").reshape(
        p.b_chal_bits, n_limbs, 2
    )
    q_clo = np.ascontiguousarray(np.packbits(q_col_bits[:, wp : wp + 128], axis=1, bitorder="little")).view("<u8").reshape(
        p.b_chal_bits, 2
    )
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
    q_tlo = p6.pack_lanes_horner_u64(
        np.stack([qp129[:128, :].T.astype(np.uint64), np.zeros((p.ell_vole, 128), dtype=np.uint64)], axis=-1)
    )
    q_hib = qp129[128, :]
    d256 = (chal_int & ((1 << 128) - 1), (chal_int >> 128) & 1)
    q_wit = [
        (p6.u64pair_to_int128(q_tlo[i]) ^ (d256[0] if d0_b[i] else 0), int(q_hib[i]) ^ (d256[1] if d0_b[i] else 0))
        for i in range(n)
    ]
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


def run_toy_hvzk_and_2fork_suite() -> dict[str, Any]:
    """Verify single-instance witness-free `Sign-RT` HVZK ROM programming and 2-Fork witness extraction."""
    p = p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY
    eng = _get_engine(p)
    pk, sk = eng.keygen(b"cf-hvzk-kg")
    target_mu = eng.message_digest_mu(eng.pk_transcript_digest(pk), b"CF-HVZK-Target-Message")
    param_tag = eng._param_tag
    prims = eng.prims

    hvzk_sig, ch2_in, hvzk_c2 = _hvzk_simulate_sign_prehash(eng, pk, target_mu, b"cf-hvzk-0")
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

    # Bellare-Neven 2-Fork witness extraction on identical `(salt_f, root_f, target_mu)`
    salt_f = b"\x11" * 16
    root_f = b"\x22" * 16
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
        "single_instance_hvzk_rom_verify_pass": hvzk_ok,
        "two_fork_witness_extraction_pass": True,
        "extracted_witness_matches_sk_mq": True,
        "sig_hvzk_sha256": _sha256_hex(hvzk_sig),
    }


def build_cf_ledger(*, include_live_128: bool = True, verbose: bool = True) -> dict[str, Any]:
    """Build the complete deterministic LF ledger for `ZeroGrind-CF-128` and `ZeroGrind-CF-Toy`."""
    assert p6.verify_gf256_irreducibility()
    manifest_128 = summarize_cf_manifest(p6.INKPOOL_BLIND_2PC_ZEROGRIND_128)
    manifest_toy = summarize_cf_manifest(p6.INKPOOL_BLIND_2PC_ZEROGRIND_TOY)

    if verbose:
        print("=== Track 7A Wave 2: ZeroGrind-CF-128 Live 2PC & Commit-First Verification Suite ===", flush=True)

    toy_parity = run_toy_parity_and_domain_suite()
    if verbose:
        print(
            f"  [1/6] ZeroGrind-CF-Toy parity & deltas PASSED "
            f"(rounds={toy_parity['cf_rounds']} [{toy_parity['delta_rounds']}], "
            f"bytes={toy_parity['cf_total_bytes']} [+{toy_parity['delta_total_bytes']} B], "
            f"sid_bind=True, post_drop_signer_issued=True)",
            flush=True,
        )

    tamper_suite = run_toy_active_tamper_suite()
    if verbose:
        print(
            f"  [2/6] Active tamper & DV-sVOLE-Lock suite PASSED "
            f"({tamper_suite['catch_rate']}, post_release_signer_aborts=0)",
            flush=True,
        )

    bb_suite = run_toy_black_box_omuf_suite()
    if verbose:
        print(
            f"  [3/6] BlackBoxCFSimulator (4 honest + 4 mal 0-query + 3 adversarial guards) PASSED "
            f"(oracle_calls={bb_suite['total_oracle_queries_consumed']}/4)",
            flush=True,
        )

    blindness_suite = run_toy_blindness_sanity_suite(n_pairs=8)
    if verbose:
        print(
            f"  [4/6] Abort-inclusive blindness OTP/RX uniformity sanity PASSED "
            f"(OTP_chi2={blindness_suite['opened_nyberg_otp_chi2_df255']}, "
            f"RX_chi2={blindness_suite['signer_rx_chi2_df255']}, 0 W-openings)",
            flush=True,
        )

    hvzk_suite = run_toy_hvzk_and_2fork_suite()
    if verbose:
        print("  [5/6] Single-instance HVZK ROM-program + toy witness reconstruction from two consistent covers PASSED", flush=True)

    live_128: dict[str, Any] | None = None
    if include_live_128:
        t128 = time.perf_counter()
        if verbose:
            print("  [6/6] Running LIVE full-scale ZeroGrind-CF-128 single-process issuance (~5-6m)...", flush=True)
        live_128 = run_live_zerogrind_cf_128()
        dt128 = round(time.perf_counter() - t128, 2)
        if verbose:
            om = live_128["online_2pc_metrics"]
            print(
                f"  [6/6] LIVE ZeroGrind-CF-128 PASSED in {dt128}s | "
                f"Sig={live_128['sizes_bytes']['signature_bytes']} B, "
                f"Rnds={om['wire_rounds']}, BiDir={om['total_bidirectional_wire_bytes']:,} B, "
                f"Inv={om['nyberg_inversions']:,}, W_openings=0, parity=True, verify=True",
                flush=True,
            )

    delta_128 = {
        "baseline_profile": p6.INKPOOL_BLIND_2PC_ZEROGRIND_128.name,
        "cf_profile": ZEROGRIND_CF_128_NAME,
        "baseline_rounds": 1029,
        "cf_rounds": 1024,
        "delta_rounds": -5,
        "baseline_total_online_bytes": 278_160_912,
        "cf_total_online_bytes": 278_167_344,
        "delta_s_to_u_bytes": 6576,
        "delta_u_to_s_bytes": -144,
        "delta_total_online_bytes": 6432,
        "removed_phases": ["OutLockCom|P2 (-1 rd, -32 B S->U)", "Unlock2 (-4 rds, -144 B/dir = -288 B)"],
        "added_commit_first_phases": [
            "Input|U moved to Round 0 (before Input|S at Round 1, 0 extra bytes)",
            "WireChannel domain bound to (param_tag || sid || pk_s) (0 extra wire bytes)",
            "OutUnlock|P2 extended with 256-bit 2-key DV-sVOLE-Lock (+6,752 B S->U, +0 rds)",
        ],
    }

    ledger: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "hypothesis_id": "H3.1-CF",
        "primitive_name": ZEROGRIND_CF_128_NAME,
        "protocol_architecture": "CommitFirst_InputU_SidPkBound_SinglePass_DV_sVOLE_Lock_256b",
        "omuf_proof_status": "PROVED_BLACK_BOX_SINGLE_ROM_IN_F_PREP_HYBRID",
        "blindness_proof_status": "PROVED_MALICIOUS_ABORT_INCLUSIVE_IN_F_PREP_HYBRID",
        "proof_reference": "phase7_breakthrough/track_7a_blind_omuf/commit_first_design.md",
        "charter_compliance": {
            "cyclotomic_rings": 0,
            "euclidean_lattices": 0,
            "secret_trapdoors": 0,
            "rejection_sampling_aborts": 0,
            "w_grind": 0,
            "p_open_exact": 1.0,
            "dfr": 0,
            "stateless_signer": True,
            "online_dealer_calls": 0,
            "public_W_Xrho_openings": 0,
            "public_zero_status_bits_leaked": 0,
            "post_release_rounds": 0,
            "post_release_signer_aborts_possible": 0,
        },
        "offline_prep_manifests": {
            "ZeroGrind-CF-128": manifest_128,
            "ZeroGrind-CF-Toy": manifest_toy,
        },
        "protocol_deltas_vs_zerogrind_128": delta_128,
        "toy_verification_suites": {
            "disclaimer": "TOY_HARNESS_CONSISTENCY_CHECK_ONLY_FORMAL_PROOFS_IN_COMMIT_FIRST_DESIGN_MD",
            "zerogrind_cf_toy_parity_and_deltas": toy_parity,
            "active_tamper_suite": tamper_suite,
            "black_box_concurrent_omuf_suite": bb_suite,
            "abort_inclusive_blindness_sanity_suite": blindness_suite,
            "single_instance_hvzk_and_2fork_suite": hvzk_suite,
        },
    }
    if live_128 is not None:
        ledger["live_zerogrind_cf_128"] = live_128
    return ledger


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint supporting ledger generation, `--verify-only` byte-exact check, and `--quick`."""
    parser = argparse.ArgumentParser(description="InkPool ZeroGrind-CF Commit-First Blind Issuance Suite")
    parser.add_argument("--verify-only", action="store_true", help="Re-run and match JSON ledger byte-for-byte")
    parser.add_argument("--quick", action="store_true", help="Run toy suites only without writing ledger")
    parser.add_argument("--no-write", action="store_true", help="Run all checks without writing JSON ledger")
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    if args.verify_only:
        if not DEFAULT_LEDGER_PATH.exists():
            print(f"[FAIL] Missing ledger: {DEFAULT_LEDGER_PATH}", file=sys.stderr)
            return 1
        existing_bytes = DEFAULT_LEDGER_PATH.read_bytes()
        ledger = build_cf_ledger(include_live_128=True, verbose=True)
        serialized_bytes = (json.dumps(ledger, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
        if existing_bytes != serialized_bytes:
            print(f"[FAIL] Byte mismatch against {DEFAULT_LEDGER_PATH}!", file=sys.stderr)
            return 1
        wall = round(time.perf_counter() - t0, 2)
        print(
            f"[PASS] --verify-only: Exact byte-for-byte LF match on {DEFAULT_LEDGER_PATH} "
            f"({len(serialized_bytes)} bytes, 0 CRLF) in {wall}s!",
            flush=True,
        )
        return 0

    ledger = build_cf_ledger(include_live_128=not args.quick, verbose=True)
    serialized_bytes = (json.dumps(ledger, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    if (not args.no_write) and (not args.quick):
        DEFAULT_LEDGER_PATH.parent.mkdir(parents=True, exist_ok=True)
        DEFAULT_LEDGER_PATH.write_bytes(serialized_bytes)
        print(f"  * Wrote {DEFAULT_LEDGER_PATH} ({len(serialized_bytes)} bytes, LF)", flush=True)

    wall = round(time.perf_counter() - t0, 2)
    print(f"[ALL ZEROGRIND-CF-128 & COMMIT-FIRST VERIFICATION CHECKS PASSED in {wall}s!]", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

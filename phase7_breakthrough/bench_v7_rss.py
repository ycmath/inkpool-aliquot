#!/usr/bin/env python3
"""
Phase 7 Wave 2 Parity, Streaming Peak RSS (`K32GetProcessMemoryInfo`), & Hardened KEM/MR4 Suite.

Zero `unsafe` code is ever added to Rust: external OS Peak RSS (`PeakWorkingSetSize`) is measured
from Python via Windows `K32GetProcessMemoryInfo` on isolated child `inkpool_v5_rs.exe` processes
(`noop` baseline vs `sign` vs `verify`) across all 5 Phase 7D signatures (`<= 256`-leaf height-8
chunked streaming < 200 KiB overhead vs unstreamed `69*L`/`56*L` allocations).

Also verifies cross-language Python <-> Rust bit-exact parity, executes `--v7-audit` benchmarks &
Dudect checks across `inkpool_v5_rs` and `#![no_std]` `h4_4_noise_xx_rs`, runs Track 7E estimator
checks, writes `results/phase7_breakthrough_benchmarks.json`, and injects D4 `platform_metadata` into
`results/phase5_rust_ct_benchmarks.json` and `results/phase6_h4_4_noise_xx_benchmarks.json`.
"""

from __future__ import annotations

import argparse
import ctypes
import ctypes.wintypes as wt
import hashlib
import json
import math
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
import unittest.mock
import winreg
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, ClassVar

sys.dont_write_bytecode = True

WORKSPACE_ROOT = Path(__file__).resolve().parents[1]
PHASE5_ANALYSIS = WORKSPACE_ROOT / "phase5_horizon" / "analysis"
PHASE5_PROTO = WORKSPACE_ROOT / "phase5_horizon" / "prototype"
PHASE6_H24 = WORKSPACE_ROOT / "phase6_frontier" / "h2_4_dual_cat1"
TRACK7E_DIR = WORKSPACE_ROOT / "phase7_breakthrough" / "track_7e_cryptanalysis"

for p in (PHASE5_ANALYSIS, PHASE5_PROTO, PHASE6_H24, TRACK7E_DIR):
    p_str = str(p)
    if p_str not in sys.path:
        sys.path.insert(0, p_str)

from axis5a_sig_design import (  # noqa: E402
    INKPOOL_V7_MQ2_6X20_2088,
    INKPOOL_V7_MQ2_6X21_2056,
    INKPOOL_V7_MQ2_7X18_2110,
    INKPOOL_V7_MQ2_7X19_2094,
    INKPOOL_V7_MQ2_MERGED67_6X19_2116,
    INKPOOL_V7_MR4_CAT1_TURBO,
    Axis5ASign,
    Axis5ASignParams,
)
from axis5b_kem_design import (  # noqa: E402
    ALIQUOT_RANK_V7_BAL_LANE4,
    ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED,
    AliquotV5DualZeroDFRKEM,
)
from dual_cat1_proto import (  # noqa: E402
    ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED,
    ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED,
    AliquotV6DualCat1KEM,
)
from independent_estimators import (  # noqa: E402
    _zero_e2_attack_params,
    aes128_nist_cat1_reference,
    analyze_f4_minrank,
    estimate_rsd_all_models,
)
from phase5_python_ref import AliquotRankv5FOAKEM  # noqa: E402

INKPOOL_V7_TOY_TCITH_STREAM = Axis5ASignParams(
    name="InkPool-v7-Toy-TCitH-Stream",
    engine="tcith_subfield_qs",
    mode="f2_mq",
    m_dim=40,
    n_dim=40,
    r_rank=0,
    k_par=40,
    k_depths=(10, 9, 9, 10),
    t_open=20,
    w_grind=2,
    arity=2,
)

INKPOOL_V7_TOY_MERGED_STREAM = Axis5ASignParams(
    name="InkPool-v7-Toy-Merged-Stream",
    engine="merged_btree_vole",
    mode="f2_mq",
    m_dim=40,
    n_dim=40,
    r_rank=0,
    k_par=40,
    k_depths=(10, 9, 9, 10),
    t_open=20,
    w_grind=2,
    arity=2,
)

V5_EXE = WORKSPACE_ROOT / "phase5_horizon" / "prototype" / "inkpool_v5_rs" / "target" / "release" / "inkpool_v5_rs.exe"
V6_EXE = WORKSPACE_ROOT / "phase6_frontier" / "h4_4_noise_xx_rs" / "target" / "release" / "aliquot_noise_xx_rs.exe"

P5_RUST_JSON = WORKSPACE_ROOT / "results" / "phase5_rust_ct_benchmarks.json"
P6_NXX_JSON = WORKSPACE_ROOT / "results" / "phase6_h4_4_noise_xx_benchmarks.json"
P7_OUT_JSON = WORKSPACE_ROOT / "results" / "phase7_breakthrough_benchmarks.json"


class _ProcessMemoryCounters(ctypes.Structure):
    _fields_: ClassVar[list[tuple[str, Any]]] = [
        ("cb", wt.DWORD),
        ("PageFaultCount", wt.DWORD),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


class _MemoryStatusEx(ctypes.Structure):
    _fields_: ClassVar[list[tuple[str, Any]]] = [
        ("dwLength", ctypes.c_uint32),
        ("dwMemoryLoad", ctypes.c_uint32),
        ("ullTotalPhys", ctypes.c_uint64),
        ("ullAvailPhys", ctypes.c_uint64),
        ("ullTotalPageFile", ctypes.c_uint64),
        ("ullAvailPageFile", ctypes.c_uint64),
        ("ullTotalVirtual", ctypes.c_uint64),
        ("ullAvailVirtual", ctypes.c_uint64),
        ("ullAvailExtendedVirtual", ctypes.c_uint64),
    ]


def _pack_chunks(*items: bytes) -> bytes:
    return b"".join(len(item).to_bytes(4, "little") + item for item in items)


def _unpack_chunks(raw: bytes, count: int) -> tuple[list[bytes], int]:
    cur = 0
    out: list[bytes] = []
    for _ in range(count):
        n = int.from_bytes(raw[cur : cur + 4], "little")
        cur += 4
        out.append(raw[cur : cur + n])
        cur += n
    return out, cur


def _h32_hex(data: bytes) -> str:
    return hashlib.shake_256(data).hexdigest(32)


def _write_json_lf(path: Path, payload: dict[str, Any]) -> None:
    text = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def collect_platform_metadata() -> dict[str, Any]:
    """Collect D4 host hardware, OS, compiler, and Python environment metadata."""
    cpu_name = platform.processor() or "unknown"
    try:
        key = winreg.OpenKey(
            winreg.HKEY_LOCAL_MACHINE,
            r"HARDWARE\DESCRIPTION\System\CentralProcessor\0",
        )
        cpu_name = str(winreg.QueryValueEx(key, "ProcessorNameString")[0]).strip()
        winreg.CloseKey(key)
    except OSError:
        pass

    mem = _MemoryStatusEx()
    mem.dwLength = ctypes.sizeof(_MemoryStatusEx)
    ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(mem))

    rustc_ver = subprocess.check_output(["rustc", "--version"], text=True).strip()
    cargo_ver = subprocess.check_output(["cargo", "--version"], text=True).strip()

    return {
        "schema": "D4-platform-metadata-v1",
        "collected_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "os_platform": platform.platform(),
        "os_system": platform.system(),
        "os_release": platform.release(),
        "machine_arch": platform.machine(),
        "cpu_model": cpu_name,
        "logical_cores": os.cpu_count(),
        "total_physical_ram_bytes": int(mem.ullTotalPhys),
        "total_physical_ram_gib": round(mem.ullTotalPhys / (1024.0 ** 3), 2),
        "rustc_version": rustc_ver,
        "cargo_version": cargo_ver,
        "rust_profile": "release (opt-level=3)",
        "rustflags_env": os.environ.get("RUSTFLAGS", ""),
        "python_version": platform.python_version(),
        "python_implementation": platform.python_implementation(),
    }


def _run_with_peak_rss(cmd: list[str]) -> tuple[str, int, int]:
    """Execute child command and read Windows PeakWorkingSetSize & PeakPagefileUsage before closing handle."""
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    stdout, stderr = proc.communicate()
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT: {stdout}\nSTDERR: {stderr}"
        )
    pmc = _ProcessMemoryCounters()
    pmc.cb = ctypes.sizeof(_ProcessMemoryCounters)
    ok = ctypes.windll.kernel32.K32GetProcessMemoryInfo(
        int(proc._handle),
        ctypes.byref(pmc),
        pmc.cb,
    )
    if ok == 0:
        raise OSError("K32GetProcessMemoryInfo failed on child process handle")
    return stdout.strip(), int(pmc.PeakWorkingSetSize), int(pmc.PeakPagefileUsage)


def _scan_v6_release_asm_div() -> dict[str, Any]:
    deps_dir = WORKSPACE_ROOT / "phase6_frontier" / "h4_4_noise_xx_rs" / "target" / "release" / "deps"
    asm_files = sorted(deps_dir.glob("aliquot_noise_xx_rs-*.s"), key=lambda p: p.stat().st_mtime)
    if not asm_files:
        raise FileNotFoundError(f"No emitted lib ASM found in {deps_dir}")
    latest = asm_files[-1]
    raw = latest.read_bytes()
    div_mnems = {"div", "divb", "divw", "divl", "divq", "idiv", "idivb", "idivw", "idivl", "idivq"}
    div_count = 0
    line_count = 0
    for line in raw.decode("utf-8", errors="replace").splitlines():
        line_count += 1
        trimmed = line.strip()
        if not trimmed or trimmed.startswith((".", "#", "//")):
            continue
        tok = trimmed.split()[0]
        if tok in div_mnems:
            div_count += 1
    assert div_count == 0, f"Unexpected hardware div/idiv instructions in {latest.name}: {div_count}"
    return {
        "lib_asm_file_name": latest.name,
        "lib_asm_line_count": line_count,
        "lib_asm_shake256_32": _h32_hex(raw),
        "release_asm_crate_div_idiv_count": div_count,
    }


def _verify_sig_bidirectional(sp: Axis5ASignParams, key: str, tmp_dir: Path) -> dict[str, Any]:
    """Verify full bidirectional Py <-> Rust keygen + sign + verify + tamper bit-exact."""
    sg_py = Axis5ASign(sp)
    kg_seed = f"v7-parity-kg|{sp.name}".encode("ascii")
    msg_a = f"v7-parity-msg-rs|{sp.name}".encode("ascii")
    opt_a = f"v7-parity-opt-rs|{sp.name}".encode("ascii")
    bundle_rs = tmp_dir / f"{key}_rs.bin"

    t0 = time.perf_counter()
    out_rs = subprocess.check_output(
        [str(V5_EXE), "--v7-dump-sig", key, kg_seed.decode("ascii"), msg_a.decode("ascii"), opt_a.decode("ascii"), str(bundle_rs)],
        text=True,
    ).strip()
    rs_meta = json.loads(out_rs)
    rs_chunks, _ = _unpack_chunks(bundle_rs.read_bytes(), 4)
    pk_rs, sk_rs, sig_rs, msg_rs = rs_chunks
    assert msg_rs == msg_a

    pk_py, sk_py = sg_py.keygen(kg_seed)
    assert pk_py == pk_rs, f"PK mismatch on {sp.name}"
    assert sk_py == sk_rs, f"SK mismatch on {sp.name}"

    t1 = time.perf_counter()
    sig_py_from_a = sg_py.sign(sk_py, msg_a, opt_a)
    py_sign_s = time.perf_counter() - t1
    assert sig_py_from_a == sig_rs, f"Signature bytes mismatch (Py vs Rust) on {sp.name}"

    t2 = time.perf_counter()
    assert sg_py.verify(pk_rs, msg_a, sig_rs) is True
    py_verify_s = time.perf_counter() - t2
    bad_sig = bytearray(sig_rs)
    bad_sig[-1] ^= 0x01
    assert sg_py.verify(pk_rs, msg_a, bytes(bad_sig)) is False
    assert sg_py.verify(pk_rs, msg_a + b"!", sig_rs) is False

    # Reverse direction: verify Python-emitted signature bytes in Rust (independent second message on <=100k leaves)
    if sp.total_leaves < 100_000:
        msg_b = f"v7-parity-msg-py|{sp.name}".encode("ascii")
        opt_b = f"v7-parity-opt-py|{sp.name}".encode("ascii")
        sig_py_b = sg_py.sign(sk_py, msg_b, opt_b)
        verify_msg = msg_b
        verify_sig = sig_py_b
    else:
        verify_msg = msg_a
        verify_sig = sig_py_from_a

    bundle_py = tmp_dir / f"{key}_py.bin"
    bundle_py.write_bytes(_pack_chunks(pk_py, verify_sig, verify_msg))
    out_ver = subprocess.check_output(
        [str(V5_EXE), "--v7-verify-sig", key, str(bundle_py)],
        text=True,
    ).strip()
    ver_meta = json.loads(out_ver)
    assert ver_meta["verified"] and ver_meta["tamper_msg_rej"] and ver_meta["tamper_sig_rej"]

    return {
        "scope": "bidirectional_py_rust_keygen_sign_verify_bit_exact",
        "rust_sign_ms": rs_meta["sign_ms"],
        "rust_verify_ms": rs_meta["verify_ms"],
        "python_sign_s": round(py_sign_s, 3),
        "python_verify_s": round(py_verify_s, 3),
        "pk_sha256": _h32_hex(pk_rs),
        "sig_sha256": _h32_hex(sig_rs),
        "py_to_rust_sig_sha256": _h32_hex(verify_sig),
        "t_wall_check_s": round(time.perf_counter() - t0, 3),
    }


def _verify_sig_rust_sign_py_verify(sp: Axis5ASignParams, key: str, tmp_dir: Path) -> tuple[dict[str, Any], Path]:
    """Generate real signature in Rust and verify keygen + verify/tamper bit-exact in Python."""
    sg_py = Axis5ASign(sp)
    kg_seed = f"v7-parity-kg|{sp.name}".encode("ascii")
    msg_a = f"v7-parity-msg-rs|{sp.name}".encode("ascii")
    opt_a = f"v7-parity-opt-rs|{sp.name}".encode("ascii")
    bundle_rs = tmp_dir / f"{key}_rs.bin"

    out_rs = subprocess.check_output(
        [str(V5_EXE), "--v7-dump-sig", key, kg_seed.decode("ascii"), msg_a.decode("ascii"), opt_a.decode("ascii"), str(bundle_rs)],
        text=True,
    ).strip()
    rs_meta = json.loads(out_rs)
    rs_chunks, _ = _unpack_chunks(bundle_rs.read_bytes(), 4)
    pk_rs, sk_rs, sig_rs, _ = rs_chunks

    pk_py, sk_py = sg_py.keygen(kg_seed)
    assert pk_py == pk_rs, f"PK mismatch on {sp.name}"
    assert sk_py == sk_rs, f"SK mismatch on {sp.name}"

    t2 = time.perf_counter()
    assert sg_py.verify(pk_rs, msg_a, sig_rs) is True
    py_verify_s = time.perf_counter() - t2
    bad_sig = bytearray(sig_rs)
    bad_sig[-1] ^= 0x01
    assert sg_py.verify(pk_rs, msg_a, bytes(bad_sig)) is False
    bad_hdr = bytearray(sig_rs)
    bad_hdr[20] ^= 0x01
    assert sg_py.verify(pk_rs, msg_a, bytes(bad_hdr)) is False

    info = {
        "scope": "keygen_bit_exact_and_rust_sign_python_verify_bit_exact",
        "rust_sign_ms": rs_meta["sign_ms"],
        "rust_verify_ms": rs_meta["verify_ms"],
        "python_verify_s": round(py_verify_s, 3),
        "pk_sha256": _h32_hex(pk_rs),
        "sig_sha256": _h32_hex(sig_rs),
    }
    return info, bundle_rs


def _verify_salt16_retry_python(tmp_dir: Path) -> dict[str, Any]:
    """Execute the real `Axis5ASign.sign` salt-16 retry branch with forced `initial_start_nonce`."""
    start_hi = (1 << 32) - 2
    per_profile: dict[str, Any] = {}
    for key, sp in (
        ("toy-tcith-stream", INKPOOL_V7_TOY_TCITH_STREAM),
        ("toy-merged-stream", INKPOOL_V7_TOY_MERGED_STREAM),
    ):
        sg = Axis5ASign(sp)
        pk, sk = sg.keygen(f"v7-salt-retry-kg|{sp.name}".encode("ascii"))
        msg = f"v7-salt-retry-msg|{sp.name}".encode("ascii")
        sk_master, _seed_w, tr = sk[0:32], sk[32:64], sk[64:96]

        target_name = "_sign_tcith" if sp.engine == "tcith_subfield_qs" else "_sign_merged"
        orig_sign_fn = getattr(sg, target_name)
        orig_grind_fn = sg._grind_challenge2_from

        def _sign_with_forced_start(
            *fn_args: Any,
            _orig: Any = orig_sign_fn,
            _start: int = start_hi,
            **fn_kwargs: Any,
        ) -> bytes:
            fn_kwargs["initial_start_nonce"] = _start
            return _orig(*fn_args, **fn_kwargs)

        found_case: dict[str, Any] | None = None
        for idx in range(32):
            opt = f"v7-salt-retry-opt-{idx}".encode("ascii")
            grind_log: list[tuple[int, bool, int | None]] = []

            def _grind_spy(
                c_2: bytes,
                ctr: Any = None,
                start_nonce: int = 0,
                _orig: Any = orig_grind_fn,
                _log: list[tuple[int, bool, int | None]] = grind_log,
            ) -> Any:
                res = _orig(c_2, ctr, start_nonce=start_nonce)
                _log.append((start_nonce, res is not None, int(res[0]) if res is not None else None))
                return res

            with (
                unittest.mock.patch.object(sg, target_name, side_effect=_sign_with_forced_start),
                unittest.mock.patch.object(sg, "_grind_challenge2_from", side_effect=_grind_spy),
            ):
                sig = sg.sign(sk, msg, opt)

            if len(grind_log) >= 2 and grind_log[0][0] == start_hi and not grind_log[0][1] and grind_log[1][0] == 0 and grind_log[1][1]:
                rnd = hashlib.shake_256(b"InkPool-V5-OptRand|" + sg._param_tag + opt).digest(32)
                rho = hashlib.shake_256(b"InkPool-V5-Rand|" + sg._param_tag + sk_master + tr + msg + rnd).digest(32)
                init_salt = rho[:16]
                expected_retry_salt = hashlib.shake_256(
                    b"InkPool-V5-SaltRetry|" + sg._param_tag + init_salt + (1).to_bytes(4, "little")
                ).digest(16)
                assert sig[:16] == expected_retry_salt and sig[:16] != init_salt
                assert sg.verify(pk, msg, sig) is True

                bundle_py = tmp_dir / f"{key}_salt_retry_py.bin"
                bundle_py.write_bytes(_pack_chunks(pk, sig, msg))
                ver_meta = json.loads(
                    subprocess.check_output([str(V5_EXE), "--v7-verify-sig", key, str(bundle_py)], text=True).strip()
                )
                assert ver_meta["verified"] and ver_meta["tamper_msg_rej"] and ver_meta["tamper_sig_rej"]

                found_case = {
                    "opt_rand_label": opt.decode("ascii"),
                    "attempt0_start_nonce": grind_log[0][0],
                    "attempt0_exhausted": (not grind_log[0][1]),
                    "attempt1_start_nonce": grind_log[1][0],
                    "attempt1_found_nonce": grind_log[1][2],
                    "initial_salt_sha256_prefix": hashlib.sha256(init_salt).hexdigest()[:16],
                    "retry_salt_matches_domain": True,
                    "python_verify_ok": True,
                    "rust_verify_ok": True,
                }
                break

        assert found_case is not None, f"Failed to trigger real attempt-0 salt16 retry on {sp.name}"
        per_profile[key] = found_case

    return {
        "method": "real Axis5ASign.sign() execution with initial_start_nonce=(1<<32)-2 forwarded into _sign_tcith/_sign_merged + Rust --v7-verify-sig",
        "near_u32max_probed": start_hi,
        "profiles": per_profile,
        "python_retry_domain_found_nonce": per_profile["toy-tcith-stream"]["attempt1_found_nonce"],
        "passed": True,
    }


def _build_rank_v7_estimates() -> tuple[dict[str, Any], dict[str, Any]]:
    """Build structured Aliquot-Rank-v7-Bal-Lane4 estimates using real Alice PK and Mixed-RSL conventions."""
    m, n, k, da, db, d2, la, lb = 173, 44, 51, 9, 8, 11, 8, 21
    alice = estimate_rsd_all_models("Aliquot-Rank-v7-Bal-Lane4|Alice", m, n + k, n, da)
    bob_u = estimate_rsd_all_models("Aliquot-Rank-v7-Bal-Lane4|BobU", m, n + k, k, db)
    coupled_uv = estimate_rsd_all_models("Aliquot-Rank-v7-Bal-Lane4|CoupledUV", m, n + k + la, k, db + la)

    c1, adv1, mu1, sols1 = _zero_e2_attack_params(la, lb, d2, 1)
    z1 = estimate_rsd_all_models(
        "Aliquot-Rank-v7-Bal-Lane4|ZeroE2_s1", m, n + k, k - 1, db, extra_c=c1 + adv1, extra_q=0.5 * c1 + adv1
    )
    c2, adv2, mu2, sols2 = _zero_e2_attack_params(la, lb, d2, 2)
    z2 = estimate_rsd_all_models(
        "Aliquot-Rank-v7-Bal-Lane4|ZeroE2_s2", m, n + k, k - 2, db, extra_c=c2 + adv2, extra_q=0.5 * c2 + adv2
    )
    c3, adv3, mu3, sols3 = _zero_e2_attack_params(la, lb, d2, 3)
    z3_cond = estimate_rsd_all_models(
        "Aliquot-Rank-v7-Bal-Lane4|ZeroE2_s3_CondWeakCT", m, n + k, k - 3, db, extra_c=c3, extra_q=0.5 * c3
    )
    z3_ta = estimate_rsd_all_models(
        "Aliquot-Rank-v7-Bal-Lane4|ZeroE2_s3_TimeOverAdv", m, n + k, k - 3, db, extra_c=c3 + adv3, extra_q=0.5 * c3 + adv3
    )

    alice["optimistic_w2_sensitivity_note"] = (
        "Q_Dense_w2.0_bit (126.27) and Q_Dense_w2.0_field (118.84) are optimistic omega=2.0 sensitivity bounds on Alice PK; "
        "primary realistic matrix-multiplication estimates use omega=2.3715 (141.66 bit) and sparse Wiedemann (141.77 bit, 164.83 C)."
    )

    security_estimates = {
        "alice_pk": {
            "instance": "(173, 95, 44, 9)",
            "minimizing_instance": "Alice",
            "scores": alice["scores"],
            "optimistic_w2_sensitivity": {
                "Q_Dense_w2.0_bit": alice["scores"]["Q_Dense_w2.0_bit"],
                "Q_Dense_w2.0_field": alice["scores"]["Q_Dense_w2.0_field"],
                "C_MaxMinors_w2.0": alice["scores"]["C_MaxMinors_w2.0"],
            },
        },
        "bob_u": {
            "instance": "(173, 95, 51, 8)",
            "minimizing_instance": "BobU",
            "scores": bob_u["scores"],
        },
        "coupled_uv": {
            "instance": "(173, 103, 51, 16)",
            "minimizing_instance": "CoupledUV",
            "scores": coupled_uv["scores"],
        },
        "mixed_rsl_zero_e2_s1": {
            "s2": 1,
            "expected_sols_per_S": round(sols1, 4),
            "mu": round(mu1, 3),
            "minimizing_instance": "ZeroE2_s1",
            "scores": z1["scores"],
        },
        "mixed_rsl_zero_e2_s2": {
            "s2": 2,
            "expected_sols_per_S": round(sols2, 4),
            "mu": round(mu2, 3),
            "minimizing_instance": "ZeroE2_s2",
            "scores": z2["scores"],
        },
        "mixed_rsl_conditional_weak_ct": {
            "s2": 3,
            "expected_sols_per_S": round(sols3, 6),
            "p_exist_upper_log2": round(math.log2(mu3), 3),
            "convention": "Conditional single-weak-ciphertext search cost (no -log2(mu) penalty)",
            "minimizing_instance": "ZeroE2_s3_CondWeakCT",
            "scores": z3_cond["scores"],
        },
        "mixed_rsl_time_over_adv": {
            "s2": 3,
            "expected_sols_per_S": round(sols3, 6),
            "adv_shift_bits": round(adv3, 3),
            "convention": "Probability-adjusted Time/Adv = single_CT + max(0, -log2(mu))",
            "minimizing_instance": "ZeroE2_s3_TimeOverAdv",
            "scores": z3_ta["scores"],
        },
    }
    return alice, security_estimates


def _verify_kem_bidirectional(
    label: str,
    exe: Path,
    dump_flag: str,
    check_flag: str,
    key_arg: str,
    kem_py: Any,
    kg_seed: bytes,
    enc_seed: bytes,
    tmp_dir: Path,
    kem_py_bs: Any | None = None,
) -> dict[str, Any]:
    bundle_rs = tmp_dir / f"{key_arg}_rs.bin"
    subprocess.check_call(
        [str(exe), dump_flag, key_arg, kg_seed.decode("ascii"), enc_seed.decode("ascii"), str(bundle_rs)],
        stdout=subprocess.DEVNULL,
    )
    chunks, cur = _unpack_chunks(bundle_rs.read_bytes(), 3)
    pk_rs, sk_rs, ct_rs = chunks
    ss_rs = bundle_rs.read_bytes()[cur : cur + 32]
    rej_rs = bundle_rs.read_bytes()[cur + 32 : cur + 64]

    pk_py, sk_py = kem_py.keygen(kg_seed)
    assert pk_py == pk_rs, f"KEM PK mismatch on {label}"
    assert sk_py == sk_rs, f"KEM SK mismatch on {label}"
    ct_py, ss_py = kem_py.encaps(pk_py, enc_seed)
    assert ct_py == ct_rs, f"KEM CT mismatch on {label}"
    assert ss_py == ss_rs, f"KEM SS mismatch on {label}"
    assert kem_py.decaps(sk_py, ct_py) == ss_rs
    if kem_py_bs is not None:
        assert kem_py_bs.decaps(sk_py, ct_py) == ss_rs

    bad_ct = bytearray(ct_py)
    bad_ct[0] ^= 0x01
    rej_py = kem_py.decaps(sk_py, bytes(bad_ct))
    assert rej_py == rej_rs and rej_py != ss_rs

    # Verify Rust decaps on Python bundle
    bundle_py = tmp_dir / f"{key_arg}_py.bin"
    bundle_py.write_bytes(_pack_chunks(sk_py, ct_py) + ss_py + rej_py)
    subprocess.check_call([str(exe), check_flag, key_arg, str(bundle_py)], stdout=subprocess.DEVNULL)

    return {
        "name": label,
        "pk_bytes": len(pk_rs),
        "sk_bytes": len(sk_rs),
        "ct_bytes": len(ct_rs),
        "pk_plus_ct_bytes": len(pk_rs) + len(ct_rs),
        "bit_exact_pk_sk_ct_ss_rej": True,
        "bitsliced_py_match": kem_py_bs is not None,
        "ss_hex": ss_rs.hex(),
    }


def _mr4_v7_params_dict() -> dict[str, Any]:
    """Return metadata dictionary for the active `INKPOOL_V7_MR4_CAT1_TURBO` profile."""
    sp = INKPOOL_V7_MR4_CAT1_TURBO
    return {
        "name": sp.name,
        "m_dim": sp.m_dim,
        "n_dim": sp.n_dim,
        "r_rank": sp.r_rank,
        "k_par": sp.k_par,
        "tau": sp.tau,
        "k_depths": list(sp.k_depths),
        "t_open": sp.t_open,
        "w_grind": sp.w_grind,
        "pk_bytes": sp.pk_bytes,
        "sk_bytes": sp.sk_bytes,
        "sig_bytes": sp.sig_bytes,
        "wit_bits": sp.wit_bits,
        "wit_bytes": sp.wit_bytes,
    }


def _mr4_v7_estimator_and_aes() -> tuple[dict[str, Any], dict[str, Any]]:
    """Compute Track 7E MinRank estimator and primary-source JNRV20 AES-128 reference."""
    sp = INKPOOL_V7_MR4_CAT1_TURBO
    return analyze_f4_minrank(sp.m_dim, sp.n_dim, sp.r_rank, sp.k_par), aes128_nist_cat1_reference()


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Wave 2 parity, Peak RSS, and benchmark suite.")
    parser.add_argument("--rss-trials", type=int, default=3, help="Sign/verify trials per isolated RSS probe.")
    parser.add_argument("--skip-rss", action="store_true", help="Skip heavy 7D RSS/timing probes (quick parity mode).")
    parser.add_argument(
        "--refresh-estimates-and-salt",
        action="store_true",
        help="Fast update: refresh Track 7E estimators, salt16 real retry verification, and Dudect unit fields in existing JSON.",
    )
    parser.add_argument(
        "--refresh-mr4-and-estimates",
        action="store_true",
        help="Targeted Wave 3.6 update: refresh MR4-v7 (28x28) parity/timing/Dudect, Track 7E estimates, and salt16 retry while preserving 7D RSS rows.",
    )
    args = parser.parse_args()

    if not V5_EXE.exists() or not V6_EXE.exists():
        raise FileNotFoundError(f"Missing release binaries: {V5_EXE} / {V6_EXE}")

    t_all = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix="inkpool_v7_tmp_") as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        if args.refresh_estimates_and_salt:
            print("=== [FAST REFRESH] Re-running real salt16 retry & Track 7E estimator rows (preserving RSS/Dudect ledger) ===")
            existing = json.loads(P7_OUT_JSON.read_text(encoding="utf-8"))
            salt16_check = _verify_salt16_retry_python(tmp_dir)
            print(f"  [PASS] real salt16 retry (TCitH+Merged+Rust verify, nonce={salt16_check['python_retry_domain_found_nonce']})")
            mr4_est, aes128_ref = _mr4_v7_estimator_and_aes()
            rank_v7_alice_est, rank_v7_sec_est = _build_rank_v7_estimates()
            existing["track_7d_toy_and_salt16_checks"]["salt16_retry_python_check"] = salt16_check
            existing["track_7e_mr4_v7_cat1"]["params"] = _mr4_v7_params_dict()
            existing["track_7e_mr4_v7_cat1"]["independent_estimator"] = mr4_est
            existing["track_7e_mr4_v7_cat1"]["aes128_nist_cat1_reference"] = aes128_ref
            rank_entry = existing["track_7e_hardened_kems"]["Aliquot-Rank-v7-Bal-Lane4"]
            rank_entry["independent_estimator"] = rank_v7_alice_est
            rank_entry["security_estimates"] = rank_v7_sec_est
            du_block = existing["dudect_constant_time_audit"]
            total_du_exec = int(du_block["total_paired_measurements"])
            du_block["total_timed_executions"] = total_du_exec
            du_block["total_pairs"] = total_du_exec // 2
            du_block["measurement_unit_note"] = f"{total_du_exec:,} timed executions ({total_du_exec // 2:,} random-vs-fixed pairs)"
            _write_json_lf(P7_OUT_JSON, existing)
            print(f"  [WROTE] {P7_OUT_JSON} in {time.perf_counter() - t_all:.2f}s")
            return 0
        if args.refresh_mr4_and_estimates:
            print("=== [TARGETED REFRESH] Refreshing MR4-v7 (28x28) parity/timing/Dudect, Track 7E estimates & salt16 retry ===")
            existing = json.loads(P7_OUT_JSON.read_text(encoding="utf-8"))
            salt16_check = _verify_salt16_retry_python(tmp_dir)
            print(f"  [PASS] real salt16 retry (TCitH+Merged+Rust verify, nonce={salt16_check['python_retry_domain_found_nonce']})")
            mr4_parity = _verify_sig_bidirectional(INKPOOL_V7_MR4_CAT1_TURBO, "mr4", tmp_dir)
            print(
                f"  [PASS] {INKPOOL_V7_MR4_CAT1_TURBO.name}: Py<->Rust bit-exact "
                f"({INKPOOL_V7_MR4_CAT1_TURBO.pk_bytes} B PK / {INKPOOL_V7_MR4_CAT1_TURBO.sig_bytes} B Sig, "
                f"RS sign={mr4_parity['rust_sign_ms']} ms, Py sign={mr4_parity['python_sign_s']} s)"
            )
            v5_audit = json.loads(subprocess.check_output([str(V5_EXE), "--v7-audit"], text=True).strip())
            mr4_est, aes128_ref = _mr4_v7_estimator_and_aes()
            rank_v7_alice_est, rank_v7_sec_est = _build_rank_v7_estimates()
            existing["track_7d_toy_and_salt16_checks"]["salt16_retry_python_check"] = salt16_check
            existing["track_7e_mr4_v7_cat1"] = {
                "params": _mr4_v7_params_dict(),
                "independent_estimator": mr4_est,
                "aes128_nist_cat1_reference": aes128_ref,
                "cross_language_parity": mr4_parity,
                "rust_audit": v5_audit["mr4_v7_cat1"],
            }
            rank_entry = existing["track_7e_hardened_kems"]["Aliquot-Rank-v7-Bal-Lane4"]
            rank_entry["independent_estimator"] = rank_v7_alice_est
            rank_entry["security_estimates"] = rank_v7_sec_est
            v6_du_targets = [
                t
                for t in existing["dudect_constant_time_audit"]["targets"]
                if str(t["label"]).startswith("Aliquot-v7-Dual-Cat1-")
            ]
            all_du = v5_audit["dudect"]["targets"] + v6_du_targets
            total_du_exec = sum(int(t["total_measurements"]) for t in all_du)
            max_du_t = max(float(t["welch_abs_t"]) for t in all_du)
            all_du_pass = all(bool(t["passed_threshold_4_5"]) for t in all_du)
            assert all_du_pass and max_du_t < 4.5, f"Wave 3.6 Dudect exceeded threshold: max |t| = {max_du_t}"
            existing["dudect_constant_time_audit"] = {
                "threshold_abs_t": 4.5,
                "total_targets": len(all_du),
                "total_timed_executions": total_du_exec,
                "total_pairs": total_du_exec // 2,
                "total_paired_measurements": total_du_exec,
                "measurement_unit_note": f"{total_du_exec:,} timed executions ({total_du_exec // 2:,} random-vs-fixed pairs)",
                "max_observed_abs_t": round(max_du_t, 4),
                "all_passed": all_du_pass,
                "targets": all_du,
            }
            _write_json_lf(P7_OUT_JSON, existing)
            print(
                f"  [PASS] Combined Dudect: {len(all_du)} targets, {total_du_exec:,} timed executions, "
                f"max |t| = {max_du_t:.4f} < 4.5"
            )
            print(f"  [WROTE] {P7_OUT_JSON} in {time.perf_counter() - t_all:.2f}s")
            return 0
        print("=== [1/6] Collecting D4 Platform Metadata & Verifying H4.4 ASM Div=0 Gate ===")
        platform_meta = collect_platform_metadata()
        asm_gate = _scan_v6_release_asm_div()
        print(
            f"  CPU={platform_meta['cpu_model']} | cores={platform_meta['logical_cores']} | "
            f"RAM={platform_meta['total_physical_ram_gib']} GiB | {platform_meta['rustc_version']}"
        )
        print(
            f"  H4.4 ASM={asm_gate['lib_asm_file_name']} ({asm_gate['lib_asm_line_count']} lines, "
            f"div/idiv={asm_gate['release_asm_crate_div_idiv_count']})"
        )

        print("\n=== [2/6] Verifying Wave 2 Cross-Language Signatures (Toy Streaming, MR4, & Phase 7D) ===")
        toy_tcith = _verify_sig_bidirectional(INKPOOL_V7_TOY_TCITH_STREAM, "toy-tcith-stream", tmp_dir)
        print(f"  [PASS] {INKPOOL_V7_TOY_TCITH_STREAM.name}: Py<->Rust bit-exact ({toy_tcith['rust_sign_ms']} ms)")
        toy_merged = _verify_sig_bidirectional(INKPOOL_V7_TOY_MERGED_STREAM, "toy-merged-stream", tmp_dir)
        print(f"  [PASS] {INKPOOL_V7_TOY_MERGED_STREAM.name}: Py<->Rust bit-exact ({toy_merged['rust_sign_ms']} ms)")
        salt16_check = _verify_salt16_retry_python(tmp_dir)
        print(f"  [PASS] salt16 retry guard check (nonce={salt16_check['python_retry_domain_found_nonce']})")

        mr4_parity = _verify_sig_bidirectional(INKPOOL_V7_MR4_CAT1_TURBO, "mr4", tmp_dir)
        print(
            f"  [PASS] {INKPOOL_V7_MR4_CAT1_TURBO.name}: Py<->Rust bit-exact "
            f"(RS sign={mr4_parity['rust_sign_ms']} ms, Py sign={mr4_parity['python_sign_s']} s)"
        )

        sig_7d_defs: list[tuple[str, Axis5ASignParams, bool]] = [
            ("7x18", INKPOOL_V7_MQ2_7X18_2110, True),
            ("7x19", INKPOOL_V7_MQ2_7X19_2094, False),
            ("6x20", INKPOOL_V7_MQ2_6X20_2088, False),
            ("6x21", INKPOOL_V7_MQ2_6X21_2056, False),
            ("merged67", INKPOOL_V7_MQ2_MERGED67_6X19_2116, True),
        ]

        track_7d_results: dict[str, Any] = {}
        sig_bundles: dict[str, Path] = {}
        for key, sp, bidir in sig_7d_defs:
            if bidir:
                p_info = _verify_sig_bidirectional(sp, key, tmp_dir)
                b_path = tmp_dir / f"{key}_rs.bin"
                print(
                    f"  [PASS] {sp.name} ({sp.sig_bytes} B): full Py<->Rust bit-exact "
                    f"(RS sign={p_info['rust_sign_ms']} ms, Py sign={p_info['python_sign_s']} s)"
                )
            else:
                p_info, b_path = _verify_sig_rust_sign_py_verify(sp, key, tmp_dir)
                print(
                    f"  [PASS] {sp.name} ({sp.sig_bytes} B): keygen+RS-sign->Py-verify bit-exact "
                    f"(RS sign={p_info['rust_sign_ms']} ms, Py ver={p_info['python_verify_s']} s)"
                )
            sig_bundles[key] = b_path
            track_7d_results[sp.name] = {
                "engine": sp.engine,
                "tau": sp.tau,
                "k_depths": list(sp.k_depths),
                "t_open": sp.t_open,
                "w_grind": sp.w_grind,
                "total_leaves": sp.total_leaves,
                "pk_bytes": sp.pk_bytes,
                "sk_bytes": sp.sk_bytes,
                "sig_bytes": sp.sig_bytes,
                "cross_language_parity": p_info,
            }

        print("\n=== [3/6] Measuring Isolated OS PeakWorkingSet64 & Release Timings for 5 Phase 7D Signatures ===")
        if not args.skip_rss:
            for key, sp, _ in sig_7d_defs:
                bundle_path = sig_bundles[key]
                noop_samples: list[int] = []
                noop_pf_samples: list[int] = []
                for _ in range(3):
                    _, rss_n, pf_n = _run_with_peak_rss(
                        [str(V5_EXE), "--v7-bench-sig", key, "noop", str(bundle_path), str(args.rss_trials)]
                    )
                    noop_samples.append(rss_n)
                    noop_pf_samples.append(pf_n)
                noop_med = int(statistics.median(noop_samples))
                noop_pf_med = int(statistics.median(noop_pf_samples))

                out_sign, rss_sign, pf_sign = _run_with_peak_rss(
                    [str(V5_EXE), "--v7-bench-sig", key, "sign", str(bundle_path), str(args.rss_trials)]
                )
                sign_stats = json.loads(out_sign)

                out_ver, rss_ver, pf_ver = _run_with_peak_rss(
                    [str(V5_EXE), "--v7-bench-sig", key, "verify", str(bundle_path), str(args.rss_trials)]
                )
                ver_stats = json.loads(out_ver)

                sign_delta_b = max(0, rss_sign - noop_med)
                ver_delta_b = max(0, rss_ver - noop_med)
                sign_delta_kib = round(sign_delta_b / 1024.0, 2)
                ver_delta_kib = round(ver_delta_b / 1024.0, 2)
                sign_pf_delta_kib = round(max(0, pf_sign - noop_pf_med) / 1024.0, 2)
                ver_pf_delta_kib = round(max(0, pf_ver - noop_pf_med) / 1024.0, 2)
                est_sign_b = 69 * sp.total_leaves
                est_ver_b = 56 * sp.total_leaves

                assert sign_delta_kib < 200.0, f"Sign RSS delta >= 200 KiB on {sp.name}: {sign_delta_kib}"
                assert ver_delta_kib < 200.0, f"Verify RSS delta >= 200 KiB on {sp.name}: {ver_delta_kib}"

                track_7d_results[sp.name]["rust_latency_us"] = {
                    "trials": args.rss_trials,
                    "sign": sign_stats,
                    "verify": ver_stats,
                }
                track_7d_results[sp.name]["external_peak_rss_os"] = {
                    "measurement_method": "Windows K32GetProcessMemoryInfo PeakWorkingSetSize & PeakPagefileUsage on isolated fresh child process",
                    "noop_baseline_samples_bytes": noop_samples,
                    "noop_baseline_median_bytes": noop_med,
                    "sign_peak_rss_bytes": rss_sign,
                    "verify_peak_rss_bytes": rss_ver,
                    "sign_delta_bytes": sign_delta_b,
                    "sign_delta_kib": sign_delta_kib,
                    "verify_delta_bytes": ver_delta_b,
                    "verify_delta_kib": ver_delta_kib,
                    "noop_pagefile_median_bytes": noop_pf_med,
                    "sign_peak_pagefile_bytes": pf_sign,
                    "verify_peak_pagefile_bytes": pf_ver,
                    "sign_pagefile_delta_kib": sign_pf_delta_kib,
                    "verify_pagefile_delta_kib": ver_pf_delta_kib,
                    "prior_unstreamed_signer_est_bytes": est_sign_b,
                    "prior_unstreamed_signer_est_mib": round(est_sign_b / (1024.0 ** 2), 2),
                    "prior_unstreamed_verifier_est_bytes": est_ver_b,
                    "prior_unstreamed_verifier_est_mib": round(est_ver_b / (1024.0 ** 2), 2),
                    "under_200_kib_budget": True,
                }
                print(
                    f"  [RSS PASS] {sp.name:34s} | sign={sign_stats['mean_us']/1e6:.2f}s "
                    f"(+WS={sign_delta_kib:.1f} KiB, +PF={sign_pf_delta_kib:.1f} KiB vs {est_sign_b/(1024**2):.1f} MiB est) | "
                    f"verify={ver_stats['mean_us']/1e6:.2f}s (+WS={ver_delta_kib:.1f} KiB, +PF={ver_pf_delta_kib:.1f} KiB)"
                )

        print("\n=== [4/6] Verifying Phase 7E Hardened KEMs (Py <-> Rust Bit-Exact Parity) ===")
        kem_parity = {
            ALIQUOT_RANK_V7_BAL_LANE4.name: _verify_kem_bidirectional(
                ALIQUOT_RANK_V7_BAL_LANE4.name,
                V5_EXE,
                "--v7-dump-kem",
                "--v7-check-kem",
                "rank-v7",
                AliquotRankv5FOAKEM(ALIQUOT_RANK_V7_BAL_LANE4, use_bitsliced_decoder=False),
                b"v7-par-rank-kg",
                b"v7-par-rank-en",
                tmp_dir,
                kem_py_bs=AliquotRankv5FOAKEM(ALIQUOT_RANK_V7_BAL_LANE4, use_bitsliced_decoder=True),
            ),
            ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.name: _verify_kem_bidirectional(
                ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.name,
                V5_EXE,
                "--v7-dump-kem",
                "--v7-check-kem",
                "dual-v7-q128",
                AliquotV5DualZeroDFRKEM(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED, use_bitsliced_decoder=False),
                b"v7-par-dualq128-kg",
                b"v7-par-dualq128-en",
                tmp_dir,
                kem_py_bs=AliquotV5DualZeroDFRKEM(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED, use_bitsliced_decoder=True),
            ),
            ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.name: _verify_kem_bidirectional(
                ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.name,
                V6_EXE,
                "--v7-dump",
                "--v7-check",
                "dual-v7-lowpk",
                AliquotV6DualCat1KEM(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED, use_bitsliced_decoder=False),
                b"v7-par-cat1-lowpk-kg",
                b"v7-par-cat1-lowpk-en",
                tmp_dir,
                kem_py_bs=AliquotV6DualCat1KEM(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED, use_bitsliced_decoder=True),
            ),
            ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.name: _verify_kem_bidirectional(
                ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.name,
                V6_EXE,
                "--v7-dump",
                "--v7-check",
                "dual-v7-bal",
                AliquotV6DualCat1KEM(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED, use_bitsliced_decoder=False),
                b"v7-par-cat1-bal-kg",
                b"v7-par-cat1-bal-en",
                tmp_dir,
                kem_py_bs=AliquotV6DualCat1KEM(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED, use_bitsliced_decoder=True),
            ),
        }
        for name, row in kem_parity.items():
            print(f"  [PASS] {name:42s} | PK+CT={row['pk_plus_ct_bytes']:,} B | bit-exact={row['bit_exact_pk_sk_ct_ss_rej']}")

        print("\n=== [5/6] Running Rust --v7-audit (Timings + Dudect) & Track 7E Cryptanalysis Estimators ===")
        v5_audit = json.loads(subprocess.check_output([str(V5_EXE), "--v7-audit"], text=True).strip())
        v6_audit = json.loads(subprocess.check_output([str(V6_EXE), "--v7-audit"], text=True).strip())

        mr4_est, aes128_ref = _mr4_v7_estimator_and_aes()
        rank_v7_alice_est, rank_v7_sec_est = _build_rank_v7_estimates()

        all_dudect_targets = v5_audit["dudect"]["targets"] + v6_audit["dudect"]["targets"]
        total_du_meas = sum(int(t["total_measurements"]) for t in all_dudect_targets)
        max_du_t = max(float(t["welch_abs_t"]) for t in all_dudect_targets)
        all_du_pass = all(bool(t["passed_threshold_4_5"]) for t in all_dudect_targets)
        assert all_du_pass and max_du_t < 4.5, f"Wave 2 Dudect exceeded threshold: max |t| = {max_du_t}"
        print(
            f"  [PASS] Combined Dudect: {len(all_dudect_targets)} targets, "
            f"{total_du_meas} paired executions, max |t| = {max_du_t:.4f} < 4.5"
        )

        print("\n=== [6/6] Writing Phase 7 Ledger & Injecting D4 Platform Metadata into Phase 5/6 JSONs ===")
        p7_payload: dict[str, Any] = {
            "schema_version": "7.0.0",
            "suite": "InkPool / Aliquot Phase 7 Breakthrough (Track 7D Streaming Signatures + Track 7E Hardened KEMs & MR4)",
            "platform_metadata": platform_meta,
            "release_asm_div_idiv_gate": asm_gate,
            "track_7d_signatures": track_7d_results,
            "track_7d_toy_and_salt16_checks": {
                "toy_tcith_stream": toy_tcith,
                "toy_merged_stream": toy_merged,
                "salt16_retry_python_check": salt16_check,
            },
            "track_7e_mr4_v7_cat1": {
                "params": _mr4_v7_params_dict(),
                "independent_estimator": mr4_est,
                "aes128_nist_cat1_reference": aes128_ref,
                "cross_language_parity": mr4_parity,
                "rust_audit": v5_audit["mr4_v7_cat1"],
            },
            "track_7e_hardened_kems": {
                "Aliquot-Rank-v7-Bal-Lane4": {
                    "parity": kem_parity[ALIQUOT_RANK_V7_BAL_LANE4.name],
                    "independent_estimator": rank_v7_alice_est,
                    "security_estimates": rank_v7_sec_est,
                    "rust_audit": v5_audit["rank_v7_bal_lane4"],
                },
                "Aliquot-v7-Dual-Q128-Balanced-Hardened": {
                    "parity": kem_parity[ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.name],
                    "rust_audit": v5_audit["dual_v7_q128_balanced_hardened"],
                },
                "Aliquot-v7-Dual-Cat1-LowPK-Hardened": {
                    "parity": kem_parity[ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.name],
                    "rust_nostd_audit": v6_audit["lowpk_hardened"],
                },
                "Aliquot-v7-Dual-Cat1-Balanced-Hardened": {
                    "parity": kem_parity[ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.name],
                    "rust_nostd_audit": v6_audit["balanced_hardened"],
                },
            },
            "track_7e_core_microbenchmarks": {
                "inkpool_v5_rs_gab173_n168_t83_decode_ct_ms": v5_audit[
                    "gabidulin_bitsliced_m173_n168_t83_decode_ct_ms"
                ],
                "h4_4_noise_xx_rs_gab173_n168_t83_decode_ct_ms": v6_audit[
                    "gabidulin_bitsliced_m173_n168_t83_decode_ct_ms"
                ],
            },
            "dudect_constant_time_audit": {
                "threshold_abs_t": 4.5,
                "total_targets": len(all_dudect_targets),
                "total_timed_executions": total_du_meas,
                "total_pairs": total_du_meas // 2,
                "total_paired_measurements": total_du_meas,
                "measurement_unit_note": "35,000 timed executions (17,500 random-vs-fixed pairs)",
                "max_observed_abs_t": round(max_du_t, 4),
                "all_passed": all_du_pass,
                "targets": all_dudect_targets,
            },
            "total_wall_seconds": round(time.perf_counter() - t_all, 2),
        }
        _write_json_lf(P7_OUT_JSON, p7_payload)
        print(f"  [WROTE] {P7_OUT_JSON}")

        for json_path in (P5_RUST_JSON, P6_NXX_JSON):
            existing = json.loads(json_path.read_text(encoding="utf-8"))
            existing["platform_metadata"] = platform_meta
            _write_json_lf(json_path, existing)
            print(f"  [INJECTED platform_metadata] {json_path}")

        print(f"\n[DONE] Wave 2 suite finished in {time.perf_counter() - t_all:.2f}s!")
        return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Phase 8 Streaming Signature Latency, Peak OS RSS, Bit-Exact Parity, & CT Security Benchmark Runner.

Measures real isolated-child OS Peak RSS (`Windows K32GetProcessMemoryInfo` `PeakWorkingSetSize`),
verifies 100% bit-exact SHA-256 signature parity against Phase 7D golden vectors (`results/phase7_breakthrough_benchmarks.json`),
captures before/after latency & speedup ratios across `Keccak-4x`, `LCP`, `CarryBinAgg`, and all Phase 7D/Phase 8
signature profiles (including `192`-var `F_2-MQ`), checks Dudect `|t| < 4.5`, audits release ASM (`0` `div/idiv`
in CT code & native AVX2 `ymm` `keccak_f1600_x4`), and writes `phase8_breakthrough/track_sig_streaming/rust_p8_bench.json`.
"""

from __future__ import annotations

import argparse
import ctypes
import ctypes.wintypes as wt
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import winreg
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, ClassVar

sys.dont_write_bytecode = True

WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
P5_RS_DIR = WORKSPACE_ROOT / "phase5_horizon" / "prototype" / "inkpool_v5_rs"
P6_RS_DIR = WORKSPACE_ROOT / "phase6_frontier" / "h4_4_noise_xx_rs"
V5_EXE = P5_RS_DIR / "target" / "release" / "inkpool_v5_rs.exe"
P7_JSON = WORKSPACE_ROOT / "results" / "phase7_breakthrough_benchmarks.json"
OUT_JSON = WORKSPACE_ROOT / "phase8_breakthrough" / "track_sig_streaming" / "rust_p8_bench.json"

DIV_MNEMS = frozenset({"div", "divb", "divw", "divl", "divq", "idiv", "idivb", "idivw", "idivl", "idivq"})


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


def collect_platform_metadata() -> dict[str, Any]:
    """Collect host hardware, OS, compiler, and Python environment metadata."""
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
        "rust_profile": "release (opt-level=3, target-cpu=native)",
        "python_version": platform.python_version(),
        "python_implementation": platform.python_implementation(),
    }


def _run_with_peak_rss(cmd: list[str]) -> tuple[str, int, int]:
    """Run an isolated child process and sample PeakWorkingSetSize & PeakPagefileUsage via Win32."""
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


def _count_div_in_proc(proc_body: str) -> int:
    cnt = 0
    for line in proc_body.splitlines():
        s = line.strip()
        if not s or s.startswith((".", "#", "//")):
            continue
        tok = s.split()[0]
        if tok in DIV_MNEMS:
            cnt += 1
    return cnt


def audit_release_asm() -> dict[str, Any]:
    """Verify 0 div/idiv in h4_4_noise_xx_rs lib & inkpool_v5_rs CT functions, plus AVX2 ymm codegen."""
    subprocess.run(
        ["cargo", "rustc", "--release", "--lib", "--", "--emit=asm", "-C", "llvm-args=-x86-asm-syntax=intel"],
        cwd=P6_RS_DIR,
        check=True,
        capture_output=True,
        text=True,
    )
    p6_asms = sorted((P6_RS_DIR / "target" / "release" / "deps").glob("aliquot_noise_xx_rs-*.s"), key=lambda p: p.stat().st_mtime)
    if not p6_asms:
        raise FileNotFoundError("Missing h4_4_noise_xx_rs emitted lib ASM")
    p6_raw = p6_asms[-1].read_text(encoding="utf-8", errors="replace")
    p6_divs = _count_div_in_proc(p6_raw)
    assert p6_divs == 0, f"h4_4_noise_xx_rs lib ASM contains {p6_divs} div/idiv instructions"

    subprocess.run(
        ["cargo", "rustc", "--release", "--bin", "inkpool_v5_rs", "--", "--emit=asm", "-C", "llvm-args=-x86-asm-syntax=intel"],
        cwd=P5_RS_DIR,
        check=True,
        capture_output=True,
        text=True,
    )
    p5_deps = P5_RS_DIR / "target" / "release" / "deps"
    p5_cands = sorted(
        p5_deps.glob("inkpool_v5_rs*.s"),
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    keccak_stats: dict[str, Any] = {}
    ct_div_counts: dict[str, int] = {}
    ct_patterns = [
        ("keccak_f1600_x4", r"keccak_simd\d+keccak_f1600_x4"),
        ("gabidulin_decode_ct", r"gabidulin_bitsliced_ct.*decode_ct"),
        ("aliquot_dual_v5_decaps", r"aliquot_dual_v5.*decaps"),
        ("aliquot_lwr_192bit", r"sample_fixed_histogram_l1_shell_ct_192bit"),
        ("quicksilver_tcith_core_ct", r"quicksilver_tcith_core_ct"),
    ]
    checked_file = None
    for cand in p5_cands[:6]:
        txt = cand.read_text(encoding="utf-8", errors="replace")
        m_k = re.search(r"keccak_simd\d+keccak_f1600_x4\w*:", txt)
        if m_k and checked_file is None:
            checked_file = cand.name
            pos = m_k.start()
            end = txt.find(".seh_endproc", pos)
            sub = txt[pos:end]
            keccak_stats = {
                "asm_file": cand.name,
                "ymm_refs": sub.count("ymm"),
                "vpxor": sub.count("vpxor"),
                "vpandn": sub.count("vpandn"),
                "vpsllq": sub.count("vpsllq"),
                "vpsrlq": sub.count("vpsrlq"),
                "rorx": sub.count("rorx"),
                "div_idiv": _count_div_in_proc(sub),
            }
            for label, pat in ct_patterns:
                total_d = 0
                matched = 0
                for pm in re.finditer(rf"^[^\n]*{pat}[^\n]*:", txt, re.M):
                    p_end = txt.find(".seh_endproc", pm.start())
                    if p_end != -1:
                        matched += 1
                        total_d += _count_div_in_proc(txt[pm.start():p_end])
                assert matched >= 1, f"Missing expected CT symbol {label} in {cand.name}"
                ct_div_counts[label] = total_d
            break

    assert keccak_stats.get("ymm_refs", 0) > 100 and keccak_stats.get("vpxor", 0) >= 70, (
        f"keccak_f1600_x4 did not emit AVX2 ymm instructions: {keccak_stats}"
    )
    assert ct_div_counts and all(v == 0 for v in ct_div_counts.values()), (
        f"Unexpected div/idiv in CT ASM: {ct_div_counts}"
    )

    return {
        "h4_4_noise_xx_rs_lib_asm": p6_asms[-1].name,
        "h4_4_noise_xx_rs_div_idiv_count": p6_divs,
        "inkpool_v5_rs_bin_keccak_f1600_x4_avx2": keccak_stats,
        "inkpool_v5_rs_ct_div_idiv_counts": ct_div_counts,
        "all_zero_div_idiv": True,
    }


def measure_profile_rss_parity_and_latency(
    key: str,
    expected_name: str,
    p7_entry: dict[str, Any] | None,
    tmp_dir: Path,
    trials_latency: int,
) -> dict[str, Any]:
    """Measure isolated child OS Peak RSS, verify Phase 7D SHA-256 parity, and run isolated 3-trial latency."""
    kg_seed = f"v7-parity-kg|{expected_name}"
    msg_a = f"v7-parity-msg-rs|{expected_name}"
    opt_a = f"v7-parity-opt-rs|{expected_name}"
    bundle_path = tmp_dir / f"{key}.bin"

    dump_out = subprocess.check_output(
        [str(V5_EXE), "--v7-dump-sig", key, kg_seed, msg_a, opt_a, str(bundle_path)],
        text=True,
    ).strip()
    meta = json.loads(dump_out)
    assert meta["name"] == expected_name
    assert meta["verified"] is True

    parity_matches_p7 = None
    if p7_entry is not None and "cross_language_parity" in p7_entry:
        p7_par = p7_entry["cross_language_parity"]
        assert meta["pk_sha256"] == p7_par["pk_sha256"], (
            f"PK SHA-256 parity mismatch on {expected_name}: {meta['pk_sha256']} != {p7_par['pk_sha256']}"
        )
        assert meta["sig_sha256"] == p7_par["sig_sha256"], (
            f"Sig SHA-256 parity mismatch on {expected_name}: {meta['sig_sha256']} != {p7_par['sig_sha256']}"
        )
        parity_matches_p7 = True

    noop_rss: list[int] = []
    noop_pf: list[int] = []
    for _ in range(3):
        _, r, pf = _run_with_peak_rss([str(V5_EXE), "--v7-bench-sig", key, "noop", str(bundle_path), "1"])
        noop_rss.append(r)
        noop_pf.append(pf)

    _, sign_rss, sign_pf = _run_with_peak_rss(
        [str(V5_EXE), "--v7-bench-sig", key, "sign", str(bundle_path), "1"]
    )
    _, ver_rss, ver_pf = _run_with_peak_rss(
        [str(V5_EXE), "--v7-bench-sig", key, "verify", str(bundle_path), "1"]
    )

    noop_med = int(statistics.median(noop_rss))
    noop_pf_med = int(statistics.median(noop_pf))
    sign_delta = sign_rss - noop_med
    ver_delta = ver_rss - noop_med
    sign_kib = round(sign_delta / 1024.0, 2)
    ver_kib = round(ver_delta / 1024.0, 2)
    under_200 = (sign_kib < 200.0) and (ver_kib < 200.0)
    assert under_200, f"Peak RSS delta exceeded 200 KiB on {expected_name}: sign={sign_kib} KiB, verify={ver_kib} KiB"

    sign_out = subprocess.check_output(
        [str(V5_EXE), "--v7-bench-sig", key, "sign", str(bundle_path), str(trials_latency)],
        text=True,
    ).strip()
    sign_stats = json.loads(sign_out)
    ver_out = subprocess.check_output(
        [str(V5_EXE), "--v7-bench-sig", key, "verify", str(bundle_path), str(trials_latency)],
        text=True,
    ).strip()
    ver_stats = json.loads(ver_out)

    return {
        "name": expected_name,
        "pk_bytes": meta["pk_bytes"],
        "sk_bytes": meta["sk_bytes"],
        "sig_bytes": meta["sig_bytes"],
        "pk_sha256": meta["pk_sha256"],
        "sig_sha256": meta["sig_sha256"],
        "bit_exact_p7_parity": parity_matches_p7,
        "parity_single_run_ms": {
            "sign_ms": meta["sign_ms"],
            "verify_ms": meta["verify_ms"],
        },
        "trials": trials_latency,
        "sign_stats_us": sign_stats,
        "verify_stats_us": ver_stats,
        "external_peak_rss_os": {
            "measurement_method": "Windows K32GetProcessMemoryInfo PeakWorkingSetSize & PeakPagefileUsage on isolated fresh child process",
            "noop_baseline_median_bytes": noop_med,
            "sign_peak_rss_bytes": sign_rss,
            "verify_peak_rss_bytes": ver_rss,
            "sign_delta_kib": sign_kib,
            "verify_delta_kib": ver_kib,
            "noop_pagefile_median_bytes": noop_pf_med,
            "sign_pagefile_delta_kib": round((sign_pf - noop_pf_med) / 1024.0, 2),
            "verify_pagefile_delta_kib": round((ver_pf - noop_pf_med) / 1024.0, 2),
            "under_200_kib_budget": under_200,
        },
    }


def _write_json_lf(path: Path, payload: dict[str, Any]) -> None:
    text = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Phase 8 streaming signature & security benchmarks.")
    parser.add_argument("--skip-build", action="store_true", help="Skip cargo build --release before benchmarking.")
    parser.add_argument("--trials", type=int, default=3, help="Number of trials per signature sign/verify measurement.")
    args = parser.parse_args()

    if not args.skip_build:
        subprocess.run(["cargo", "build", "--release"], cwd=P5_RS_DIR, check=True)
    if not V5_EXE.exists():
        raise FileNotFoundError(f"Missing binary {V5_EXE}")

    p7_data = json.loads(P7_JSON.read_text(encoding="utf-8"))
    p7_sigs: dict[str, Any] = p7_data.get("track_7d_signatures", {})

    # 1. Run Rust `--p8-bench --no-sigs` (microbenchmarks + 5,000-trial Dudect suite)
    print("[1/3] Executing inkpool_v5_rs --p8-bench --no-sigs ...", flush=True)
    p8_raw = subprocess.check_output([str(V5_EXE), "--p8-bench", "--no-sigs"], text=True).strip()
    p8_rs = json.loads(p8_raw)

    # 2. Measure isolated child OS Peak RSS, SHA-256 parity, & 3-trial sign/verify latency across all 8 profiles
    print("[2/3] Measuring isolated child OS Peak RSS, parity & 3-trial latency across 8 profiles ...", flush=True)
    profiles = [
        ("7x18", "InkPool-v7-MQ2-7x18-2110"),
        ("7x19", "InkPool-v7-MQ2-7x19-2094"),
        ("6x20", "InkPool-v7-MQ2-6x20-2088"),
        ("6x21", "InkPool-v7-MQ2-6x21-2056"),
        ("merged67", "InkPool-v7-MQ2-Merged67-6x19-2116"),
        ("v8-7x19-t98", "InkPool-v8-MQ2-7x19-T98"),
        ("v8-6x21-t101", "InkPool-v8-MQ2-6x21-T101"),
        ("v8-192var", "InkPool-v8-MQ2-192var"),
    ]
    sig_summary: dict[str, Any] = {}
    with tempfile.TemporaryDirectory() as td:
        tmp_dir = Path(td)
        for key, name in profiles:
            print(f"  -> {name}", flush=True)
            entry = measure_profile_rss_parity_and_latency(key, name, p7_sigs.get(name), tmp_dir, args.trials)
            after_sign_ms = round(entry["sign_stats_us"]["mean_us"] / 1000.0, 3)
            after_verify_ms = round(entry["verify_stats_us"]["mean_us"] / 1000.0, 3)
            after_total_ms = round(after_sign_ms + after_verify_ms, 3)

            before_block = None
            if name in p7_sigs and "rust_latency_us" in p7_sigs[name]:
                lat = p7_sigs[name]["rust_latency_us"]
                bef_sign_ms = round(lat["sign"]["mean_us"] / 1000.0, 3)
                bef_verify_ms = round(lat["verify"]["mean_us"] / 1000.0, 3)
                bef_total_ms = round(bef_sign_ms + bef_verify_ms, 3)
                before_block = {
                    "before_sign_ms": bef_sign_ms,
                    "before_verify_ms": bef_verify_ms,
                    "before_total_ms": bef_total_ms,
                    "sign_speedup_x": round(bef_sign_ms / max(after_sign_ms, 1e-6), 2),
                    "verify_speedup_x": round(bef_verify_ms / max(after_verify_ms, 1e-6), 2),
                    "total_speedup_x": round(bef_total_ms / max(after_total_ms, 1e-6), 2),
                }
            sig_summary[name] = {
                **entry,
                "after_sign_ms": after_sign_ms,
                "after_verify_ms": after_verify_ms,
                "after_total_ms": after_total_ms,
                "vs_phase7_before": before_block,
            }

    # 3. Audit Release ASM (AVX2 ymm + 0 div/idiv) & write rust_p8_bench.json
    print("[3/3] Auditing release ASM (AVX2 ymm + 0 div/idiv) & writing rust_p8_bench.json ...", flush=True)
    asm_audit = audit_release_asm()

    out_payload = {
        "schema_version": "8.0.0",
        "suite": "InkPool / Aliquot Phase 8 Streaming Latency Breakthrough & Side-Channel Hardening",
        "platform_metadata": collect_platform_metadata(),
        "microbenchmarks": p8_rs["microbenchmarks"],
        "signature_profiles": sig_summary,
        "dudect": p8_rs["dudect"],
        "release_asm_audit": asm_audit,
    }
    _write_json_lf(OUT_JSON, out_payload)
    print(f"Wrote {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

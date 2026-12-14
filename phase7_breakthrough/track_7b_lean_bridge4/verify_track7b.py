#!/usr/bin/env python3
"""Standalone verification gate for Track 7B (Bridge-4 Packed Refinement).

Run with: python -B verify_track7b.py
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import time
from pathlib import Path

MODULES = [
    "Bridge4PackedLayer4A",
    "Bridge4PackedLayer4B",
    "Bridge4PackedRefinement",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_WORD_RE = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|opaque|Mathlib)\b"
)
BANNED_RAW_PATTERNS = [
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
    ("@[extern", re.compile(r"@\[\s*extern\b")),
    ("@[implemented_by", re.compile(r"@\[\s*implemented_by\b")),
]


def strip_lean_comments(src: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments outside strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    in_string = False
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_string = False
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    if block_depth != 0:
        raise ValueError("Unclosed block comment in Lean source")
    return "".join(out)


def extract_theorems(stripped_src: str) -> tuple[list[str], list[str]]:
    """Return (public_full_names, private_full_names) from comment-stripped Lean source."""
    ns_stack: list[str] = []
    public_names: list[str] = []
    private_names: list[str] = []

    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$")
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")
    thm_re = re.compile(r"^\s*(?:(private)\s+)?theorem\s+([A-Za-z0-9_'.]+)\b")

    for line in stripped_src.splitlines():
        m_ns = ns_re.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = end_re.match(line)
        if m_end:
            if ns_stack:
                top = ns_stack[-1]
                arg = m_end.group(1)
                if arg is None or arg == top or top.endswith("." + arg):
                    ns_stack.pop()
            continue
        m_thm = thm_re.match(line)
        if m_thm:
            is_priv = m_thm.group(1) is not None
            raw_name = m_thm.group(2)
            full_name = ".".join(ns_stack + [raw_name]) if ns_stack else raw_name
            if is_priv:
                private_names.append(full_name)
            else:
                public_names.append(full_name)

    return public_names, private_names


def build_lean_env(track_dir: Path, h4_olean_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    local_olean_dir = track_dir / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = str(local_olean_dir) + os.pathsep + str(h4_olean_dir)
    return env


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str], stdin_text: str | None = None) -> tuple[int, str, str, float]:
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        input=stdin_text,
        text=True,
        capture_output=True,
        encoding="utf-8",
    )
    dt = time.monotonic() - t0
    return proc.returncode, proc.stdout, proc.stderr, dt


def check_hygiene(track_dir: Path, repo_root: Path, env: dict[str, str]) -> list[str]:
    failures: list[str] = []

    toolchain_path = track_dir / "lean-toolchain"
    if not toolchain_path.is_file():
        failures.append("Missing lean-toolchain")
    else:
        tc = toolchain_path.read_text(encoding="utf-8").strip()
        if tc != "leanprover/lean4:v4.36.0":
            failures.append(f"Unexpected lean-toolchain: {tc!r}")

    rc, out, err, _ = run_cmd(["lean", "--version"], track_dir, env)
    if rc != 0 or "4.36.0" not in out:
        failures.append(f"lean --version check failed: rc={rc}, out={out!r}, err={err!r}")
    else:
        print(f"[OK] Lean toolchain: {out.strip()}")

    checked_lf = 0
    for p in sorted(track_dir.rglob("*")):
        if ".lake" in p.parts:
            continue
        if p.is_dir() and p.name == "__pycache__":
            failures.append(f"Disallowed __pycache__ directory present: {p}")
            continue
        if p.is_file() and (p.suffix in {".lean", ".md", ".py"} or p.name == "lean-toolchain"):
            data = p.read_bytes()
            cr_count = data.count(b"\r")
            checked_lf += 1
            if cr_count != 0:
                failures.append(f"CRLF detected ({cr_count} \\r bytes) in {p}")
    if not any("CRLF" in f for f in failures):
        print(f"[OK] Pure LF verified across {checked_lf} files (0 \\r bytes, 0 __pycache__)")

    rc, out, err, _ = run_cmd(["git", "status", "--short", "-uall"], repo_root, env)
    if rc != 0:
        failures.append(f"git status failed: rc={rc}, err={err!r}")
    else:
        bad_paths: list[str] = []
        track_rel = "phase7_breakthrough/track_7b_lean_bridge4/"
        phase7_rel = "phase7_breakthrough/"
        phase6_rel = "phase6_frontier/"
        sibling_count = 0
        for line in out.splitlines():
            if not line.strip():
                continue
            status_code = line[:2]
            path_part = line[3:].strip().strip('"')
            if " -> " in path_part:
                path_part = path_part.split(" -> ", 1)[1].strip().strip('"')
            if path_part.startswith(phase6_rel):
                bad_paths.append(line)
            elif status_code == "??":
                if path_part.startswith(track_rel):
                    continue
                elif path_part.startswith(phase7_rel):
                    sibling_count += 1
                else:
                    bad_paths.append(line)
            else:
                if not path_part.startswith(track_rel):
                    bad_paths.append(line)
        if bad_paths:
            failures.append("Files modified outside permitted scope:\n  " + "\n  ".join(bad_paths))
        else:
            print(
                f"[OK] Git scope check: 0 tracked changes outside Track 7B; "
                f"0 files touched in phase6_frontier/ or outside phase7_breakthrough/ "
                f"({sibling_count} sibling track files ignored)"
            )

    return failures


def check_banned_tokens(track_dir: Path) -> list[str]:
    failures: list[str] = []
    for mod in MODULES:
        path = track_dir / f"{mod}.lean"
        raw = path.read_text(encoding="utf-8")
        stripped = strip_lean_comments(raw)

        word_hits = BANNED_WORD_RE.findall(stripped)
        if word_hits:
            failures.append(f"{mod}.lean: banned tokens in code: {sorted(set(word_hits))}")

        for label, pat in BANNED_RAW_PATTERNS:
            if pat.search(stripped) or pat.search(raw):
                failures.append(f"{mod}.lean: banned pattern {label} detected")

    if not failures:
        print("[OK] Banned-token scan: 0 hits for sorry/admit/axiom/native_decide/unsafe/opaque/@[extern]/@[implemented_by]/Mathlib")
    return failures


def compile_modules(track_dir: Path, env: dict[str, str]) -> list[str]:
    failures: list[str] = []
    olean_dir = track_dir / ".lake" / "build" / "lib" / "lean"
    olean_dir.mkdir(parents=True, exist_ok=True)
    for mod in MODULES:
        old = olean_dir / f"{mod}.olean"
        if old.exists():
            old.unlink()

    for mod in MODULES:
        src = f"{mod}.lean"
        out_olean = olean_dir / f"{mod}.olean"
        rc, out, err, dt = run_cmd(
            ["lean", "-R", ".", "-o", str(out_olean), src],
            track_dir,
            env,
        )
        if rc != 0 or out.strip() or err.strip():
            failures.append(
                f"Compile issue in {src}: rc={rc}, time={dt:.2f}s, stdout={out!r}, stderr={err!r}"
            )
        else:
            print(f"[OK] Compiled {src} -> {out_olean.relative_to(track_dir)} ({dt:.2f}s, 0 warnings/errors)")
    return failures


def parse_axiom_output(output: str, expected_names: list[str]) -> tuple[dict[str, tuple[str, ...]], list[str]]:
    errors: list[str] = []
    for line in output.splitlines():
        if re.match(r"^(?:<stdin>:\d+:\d+:\s*)?(?:warning|error):\s", line) or "sorryAx" in line:
            errors.append(f"Unexpected compiler diagnostic: {line}")

    by_name: dict[str, tuple[str, ...]] = {}
    no_ax_re = re.compile(r"'([^']+)'\s+does not depend on any axioms\b")
    dep_ax_re = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)

    for m_no in no_ax_re.finditer(output):
        by_name[m_no.group(1)] = ()

    for m_dep in dep_ax_re.finditer(output):
        axs = tuple(a.strip() for a in m_dep.group(2).split(",") if a.strip())
        by_name[m_dep.group(1)] = axs

    for name in expected_names:
        if name not in by_name:
            errors.append(f"Missing #print axioms output for {name}")
        else:
            bad = [a for a in by_name[name] if a not in ALLOWED_AXIOMS]
            if bad:
                errors.append(f"{name} uses disallowed axioms: {bad}")

    return by_name, errors


def check_all_axioms(track_dir: Path, env: dict[str, str]) -> list[str]:
    failures: list[str] = []
    grand_pub = 0
    grand_priv = 0
    grand_zero = 0
    grand_pq = 0
    grand_pcq = 0
    grand_other = 0

    for mod in MODULES:
        src = (track_dir / f"{mod}.lean").read_text(encoding="utf-8")
        stripped = strip_lean_comments(src)
        pub_names, priv_names = extract_theorems(stripped)
        if not pub_names:
            failures.append(f"{mod}.lean: no public theorems found")
            continue

        stdin_lines = [f"import {mod}"] + [f"#print axioms {name}" for name in pub_names]
        stdin_text = "\n".join(stdin_lines) + "\n"
        rc, out, err, dt = run_cmd(["lean", "-R", ".", "--stdin"], track_dir, env, stdin_text=stdin_text)
        combined = "\n".join(part for part in (out, err) if part)
        if rc != 0:
            failures.append(f"{mod} #print axioms failed: rc={rc}, output={combined!r}")
            continue

        by_name, parse_errs = parse_axiom_output(combined, pub_names)
        if parse_errs:
            failures.extend(f"{mod}: {e}" for e in parse_errs)
            continue

        zero_cnt = 0
        pq_cnt = 0
        pcq_cnt = 0
        other_cnt = 0
        for name in pub_names:
            ax_set = set(by_name[name])
            if not ax_set:
                zero_cnt += 1
            elif ax_set == {"propext", "Quot.sound"}:
                pq_cnt += 1
            elif ax_set == {"propext", "Classical.choice", "Quot.sound"}:
                pcq_cnt += 1
            else:
                other_cnt += 1
                print(f"  [INFO] {name}: axioms={sorted(ax_set)}")

        grand_pub += len(pub_names)
        grand_priv += len(priv_names)
        grand_zero += zero_cnt
        grand_pq += pq_cnt
        grand_pcq += pcq_cnt
        grand_other += other_cnt
        print(
            f"[OK] {mod}: {len(pub_names)} public (+{len(priv_names)} private = {len(pub_names) + len(priv_names)}) theorems | "
            f"0-axiom={zero_cnt}, [propext,Quot.sound]={pq_cnt}, [propext,Classical.choice,Quot.sound]={pcq_cnt}, other-allowed={other_cnt} ({dt:.2f}s)"
        )

    print(
        f"[TOTAL] {grand_pub} public (+{grand_priv} private = {grand_pub + grand_priv}) theorems | "
        f"0-axiom={grand_zero}, [propext,Quot.sound]={grand_pq}, [propext,Classical.choice,Quot.sound]={grand_pcq}, other-allowed={grand_other}"
    )
    return failures


def main() -> int:
    track_dir = Path(__file__).resolve().parent
    repo_root = track_dir.parent.parent
    h4_olean_dir = repo_root / "phase6_frontier" / "h4_4_lean4" / ".lake" / "build" / "lib" / "lean"

    if not h4_olean_dir.is_dir():
        print(f"[FAIL] Read-only dependency .olean dir missing: {h4_olean_dir}", file=sys.stderr)
        return 1

    env = build_lean_env(track_dir, h4_olean_dir)
    all_failures: list[str] = []
    all_failures.extend(check_hygiene(track_dir, repo_root, env))
    all_failures.extend(check_banned_tokens(track_dir))
    compile_failures = compile_modules(track_dir, env)
    all_failures.extend(compile_failures)
    if not compile_failures:
        all_failures.extend(check_all_axioms(track_dir, env))

    if all_failures:
        print("\n[FAIL] Verification errors detected:", file=sys.stderr)
        for f in all_failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print("\n[PASS] Track 7B verification gate passed with 0 errors.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

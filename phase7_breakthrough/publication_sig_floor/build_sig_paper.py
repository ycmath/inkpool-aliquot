#!/usr/bin/env python3
"""Deterministic LNCS build gate for sig_floor_paper.pdf and sig_floor_paper_anon.pdf.

    python -B build_sig_paper.py [--figures] [--no-publish] [--anonymous | --both] [--log-dir DIR]
"""

from __future__ import annotations

import argparse
import contextlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
JOB = "sig_floor_paper"
MAX_LATEX_PASSES = 8
WARNING = re.compile(r"^(?:LaTeX(?: Font)? Warning|Package \S+ Warning|Class \S+ Warning)\b")
RERUN = re.compile(r"Rerun to get|Label\(s\) may have changed|has changed\. Rerun")
# llncs + hyperref emits harmless bookmark/pdfstring or hyperref hyperxmp? Check zero warnings ideally.
FORBIDDEN_IN_PDF = {
    "date or document identifier": re.compile(rb"/CreationDate|/ModDate|/ID\s*\["),
    "absolute file-system path": re.compile(rb"[A-Za-z]:[\\/](?:Users|Documents and Settings)[\\/]|/(?:home|Users)/[A-Za-z0-9._-]+/"),
    "session identifier": re.compile(rb"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"),
}
FORBIDDEN_IN_ANON_PDF = {
    "author given name": re.compile(rb"Won\s+Chul", re.IGNORECASE),
    "author initials": re.compile(rb"W\.?\s*C\.?\s*Yang", re.IGNORECASE),
    "author email": re.compile(rb"wcy0969", re.IGNORECASE),
    "author affiliation": re.compile(rb"Independent\s+Researcher", re.IGNORECASE),
    "github handle": re.compile(rb"wcygenuine", re.IGNORECASE),
    "github handle (public)": re.compile(rb"ycmath", re.IGNORECASE),
    "github URL": re.compile(rb"github\.com", re.IGNORECASE),
    "InkPool identifier": re.compile(rb"InkPool", re.IGNORECASE),
    "Aliquot identifier": re.compile(rb"Aliquot", re.IGNORECASE),
    "Orthos identifier": re.compile(rb"Orthos", re.IGNORECASE),
}
ANON_BIB_FORBIDDEN = re.compile(r"InkPoolRepo|Won Chul|wcygenuine|ycmath|github\.com", re.IGNORECASE)


def _run(cmd: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, errors="replace")


def _warnings(log: str) -> list[str]:
    lines = log.splitlines()
    found = []
    for i, line in enumerate(lines):
        if WARNING.match(line):
            wrapped = len(line) >= 79 and i + 1 < len(lines)
            found.append(line + (lines[i + 1] if wrapped else ""))
    found.extend(re.findall(r"pdfTeX warning[^\n]*", log))
    return found


def _pdf_blobs(raw: bytes) -> list[bytes]:
    streams = []
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", raw, re.S):
        with contextlib.suppress(zlib.error):
            streams.append(zlib.decompress(m.group(1)))
    return [raw, *streams]


def _strip_bib_entry(bib_text: str, target_key: str) -> str:
    m = re.search(rf"^@\w+\{{\s*{re.escape(target_key)}\s*,", bib_text, re.M)
    if m is None:
        raise ValueError(f"bibliography entry {target_key!r} not found")
    brace_pos = bib_text.find("{", m.start())
    depth = 0
    end = brace_pos
    while end < len(bib_text):
        ch = bib_text[end]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                end += 1
                break
        end += 1
    else:
        raise ValueError(f"unbalanced braces in bibliography entry {target_key!r}")
    while end < len(bib_text) and bib_text[end] in " \t\r\n":
        end += 1
    head = bib_text[: m.start()].rstrip()
    tail = bib_text[end:]
    if head and tail:
        return f"{head}\n\n{tail}"
    return f"{head}\n" if head else tail


def _check_anon_pdf(pdf_path: Path, raw: bytes) -> list[str]:
    problems: list[str] = []
    text_res = subprocess.run(["pdftotext", "-q", "-enc", "UTF-8", str(pdf_path), "-"], capture_output=True, check=False)
    if text_res.returncode != 0:
        problems.append("pdftotext failed on anonymous PDF")
        text_bytes = b""
    else:
        text_bytes = text_res.stdout
    blobs = [*_pdf_blobs(raw), text_bytes, text_bytes.decode("utf-8", errors="replace").replace("\u00a0", " ").encode("utf-8")]
    hits = [n for n, pat in FORBIDDEN_IN_ANON_PDF.items() if any(pat.search(b) for b in blobs)]
    if hits:
        problems.append(f"forbidden anonymous PDF identifiers: {hits}")
    info_res = subprocess.run(["pdfinfo", str(pdf_path)], capture_output=True, text=True, errors="replace")
    if info_res.returncode != 0:
        problems.append("pdfinfo failed on anonymous PDF")
    else:
        meta: dict[str, str] = {}
        for ln in info_res.stdout.splitlines():
            if ":" in ln:
                k, v = ln.split(":", 1)
                meta[k.strip()] = v.strip()
        problems.extend(
            f"pdfinfo {key} must be empty (got {meta.get(key)!r})"
            for key in ("Author", "Creator", "Producer")
            if key not in meta or meta[key] != ""
        )
    return problems


def build(log_dir: Path | None, publish: bool, anonymous: bool = False) -> int:
    problems: list[str] = []
    print("figure gate")
    fig_res = subprocess.run([sys.executable, "-B", str(HERE / "figures" / "make_sig_figures.py"), "--verify-only"], capture_output=True, text=True, errors="replace")
    for line in fig_res.stdout.strip().splitlines():
        print(f"  {line}")
    if fig_res.returncode != 0:
        problems.append("make_sig_figures.py --verify-only failed")

    print("number gate")
    num_res = subprocess.run([sys.executable, "-B", str(HERE / "verify_sig_numbers.py")], capture_output=True, text=True, errors="replace")
    for line in num_res.stdout.strip().splitlines():
        print(f"  {line}")
    if num_res.returncode != 0:
        problems.append("verify_sig_numbers.py failed")

    job = f"{JOB}_anon" if anonymous else JOB
    tmp = Path(tempfile.mkdtemp(prefix=f"{job}_"))
    env = dict(os.environ)
    sep = os.pathsep
    env["BSTINPUTS"] = f"{HERE}{sep}{env.get('BSTINPUTS', '')}"
    orig_bib = (HERE / "references.bib").read_text(encoding="utf-8")
    orig_keys = set(re.findall(r"^@\w+\{([^,\s]+),", orig_bib, re.M))
    if anonymous:
        bib_text = _strip_bib_entry(orig_bib, "InkPoolRepo")
        anon_keys = set(re.findall(r"^@\w+\{([^,\s]+),", bib_text, re.M))
        expected_anon = orig_keys - {"InkPoolRepo"}
        assert anon_keys == expected_anon, f"anonymous bib keys mismatch: diff={anon_keys ^ expected_anon}"
        assert ANON_BIB_FORBIDDEN.search(bib_text) is None, "forbidden identifier remains in references_anon.bib"
        (tmp / "references_anon.bib").write_text(bib_text, encoding="utf-8", newline="\n")
        env["BIBINPUTS"] = f"{tmp}{sep}{HERE}{sep}{env.get('BIBINPUTS', '')}"
        latex = [
            "pdflatex", "-interaction=nonstopmode", "-halt-on-error",
            f"-output-directory={tmp}", f"-jobname={job}",
            r"\def\anonymousbuild{1}\input{sig_floor_paper.tex}",
        ]
        bibtex_cmd = ["bibtex", f"--include-directory={HERE}", f"--include-directory={tmp}", job]
    else:
        bib_text = orig_bib
        env["BIBINPUTS"] = f"{HERE}{sep}{env.get('BIBINPUTS', '')}"
        latex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"-output-directory={tmp}", f"{JOB}.tex"]
        bibtex_cmd = ["bibtex", f"--include-directory={HERE}", job]

    aux, pdf = tmp / f"{job}.aux", tmp / f"{job}.pdf"
    try:
        for cmd, cwd in ((latex, HERE), (bibtex_cmd, tmp), (latex, HERE)):
            res = _run(cmd, cwd, env)
            if res.returncode != 0:
                tail = "\n".join((res.stdout + res.stderr).splitlines()[-40:])
                print(f"[FAIL] {cmd[0]} exited {res.returncode}\n{tail}")
                return 1
        passes, settled = 2, False
        while not settled and passes < MAX_LATEX_PASSES:
            before = aux.read_bytes()
            res = _run(latex, HERE, env)
            passes += 1
            if res.returncode != 0:
                print(f"[FAIL] pdflatex exited {res.returncode}")
                return 1
            settled = aux.read_bytes() == before

        log = (tmp / f"{job}.log").read_text(encoding="utf-8", errors="replace")
        blg = (tmp / f"{job}.blg").read_text(encoding="utf-8", errors="replace")
        flat = log.replace("\n", "")
        if not settled or RERUN.search(flat):
            problems.append("cross-references unstable")
        first = pdf.read_bytes()
        res = _run(latex, HERE, env)
        reproducible = res.returncode == 0 and pdf.read_bytes() == first
        if not reproducible:
            problems.append("PDF not byte-reproducible")

        overfull_h = re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)
        overfull_v = re.findall(r"Overfull \\vbox \(([0-9.]+)pt too high\)", log)
        undefined = sorted(set(re.findall(r"(?:Reference|Citation) `([^']+)' on page", flat)))
        multiply = sorted(set(re.findall(r"Label `([^']+)' multiply defined", flat)))
        bib_warn = [ln for ln in blg.splitlines() if ln.startswith("Warning--")]
        warnings = _warnings(log)
        bib_keys = set(re.findall(r"^@\w+\{([^,\s]+),", bib_text, re.M))
        cited = set(re.findall(r"\\bibcite\{([^}]+)\}", aux.read_text(encoding="utf-8", errors="replace")))
        uncited = sorted(bib_keys - cited)
        pages = re.search(r"Output written on .*?\((\d+) pages?", flat)
        forbidden = [n for n, pat in FORBIDDEN_IN_PDF.items() if any(pat.search(b) for b in _pdf_blobs(first))]

        if overfull_h:
            problems.append(f"{len(overfull_h)} overfull hbox(es), widest {max(map(float, overfull_h)):.1f}pt")
        if overfull_v:
            problems.append(f"{len(overfull_v)} overfull vbox(es)")
        if undefined:
            problems.append(f"undefined refs/cites: {undefined}")
        if multiply:
            problems.append(f"multiply defined labels: {multiply}")
        if bib_warn:
            problems.append(f"{len(bib_warn)} BibTeX warning(s)")
        if uncited:
            problems.append(f"{len(uncited)} uncited bib entries: {uncited}")
        if warnings:
            problems.append(f"{len(warnings)} LaTeX warnings: {warnings[:5]}")
        if forbidden:
            problems.append(f"forbidden PDF metadata: {forbidden}")
        if anonymous:
            expected_count = len(orig_keys) - 1
            if len(bib_keys) != expected_count:
                problems.append(f"expected {expected_count} anonymous bib entries, got {len(bib_keys)}")
            problems.extend(_check_anon_pdf(pdf, first))

        if log_dir is not None:
            log_dir.mkdir(parents=True, exist_ok=True)
            for ext in ("log", "blg"):
                shutil.copyfile(tmp / f"{job}.{ext}", log_dir / f"{job}.{ext}")

        print(f"{job}: {pages.group(1) if pages else '?'} pages, {passes} passes, {len(bib_keys)} refs ({len(uncited)} uncited)")
        for msg in problems:
            print(f"  [FAIL] {msg}")
        if problems:
            return 1
        target = HERE / f"{job}.pdf"
        if publish:
            fd, staged = tempfile.mkstemp(dir=HERE, prefix=f".{job}.", suffix=".staged")
            try:
                with os.fdopen(fd, "wb") as fh:
                    fh.write(first)
                os.replace(staged, target)
            finally:
                if os.path.exists(staged):
                    os.remove(staged)
            print(f"[PASS] published {target.name} ({len(first)} bytes)")
        else:
            print(f"[PASS] verified {target.name} ({len(first)} bytes; --no-publish)")
        return 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--figures", action="store_true")
    ap.add_argument("--log-dir", type=Path, default=None)
    ap.add_argument("--no-publish", action="store_true")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--anonymous", action="store_true")
    mode.add_argument("--both", action="store_true")
    args = ap.parse_args()
    if args.figures:
        res = subprocess.run([sys.executable, "-B", str(HERE / "figures" / "make_sig_figures.py")])
        if res.returncode != 0:
            return res.returncode
    modes = (False, True) if args.both else (args.anonymous,)
    for anon in modes:
        rc = build(args.log_dir, publish=not args.no_publish, anonymous=anon)
        if rc != 0:
            return rc
    return 0


if __name__ == "__main__":
    sys.exit(main())

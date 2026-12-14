#!/usr/bin/env python3
"""Verified build of the InkPool / Aliquot monograph.

    python build_paper.py                 # validate, then publish paper_phase5_en.pdf
    python build_paper.py --figures       # regenerate figures/*.pdf from the ledgers first
    python build_paper.py --log-dir DIR   # additionally keep the .log/.blg files in DIR
    python build_paper.py --no-publish    # validate only; leave the published PDF untouched

The document is compiled in a temporary directory outside the repository, so no
auxiliary file (.aux, .log, .out, .toc, .bbl, .blg) is written next to the sources.
The PDF is published only if every check below passes; publication is one atomic
rename, so a failed build never replaces or truncates the existing PDF.

Checks, all of which must pass:
  1. verify_paper_numbers.py (every number bound to its ledger field, mutation self-test);
  2. pdfLaTeX and BibTeX exit with status zero;
  3. the cross-references settle: the .aux file is identical in two consecutive passes;
  4. no overfull \\hbox and no overfull \\vbox;
  5. no undefined reference or citation and no multiply defined label;
  6. no BibTeX warning, and every entry of references.bib is cited;
  7. no LaTeX or package warning other than the four notices that the cryptocode
     package emits while it is loaded, counted by counter name: each counter at most
     once, whatever line number the notice reports (an in-memory self-test checks
     this rule before every build);
  8. one further pass reproduces the PDF byte for byte, and the PDF contains no
     date, no document identifier and no absolute file-system path.
"""

from __future__ import annotations

import argparse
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
ROOTS = {"en": "paper_phase5_en"}

MAX_LATEX_PASSES = 8
WARNING = re.compile(r"^(?:LaTeX(?: Font)? Warning|Package \S+ Warning|Class \S+ Warning)\b")
RERUN = re.compile(r"Rerun to get|Label\(s\) may have changed|has changed\. Rerun")
# The cryptocode package defines helper counters H<name> whose \theH<name> macros already exist under
# recent LaTeX kernels.  It reports that once per counter while it is loaded, for every document.
KNOWN_NOTICE = re.compile(r"^LaTeX Warning: Command `\\theH(@pclinenumber|pclinenumber|pcgamecounter|pcrlinenumber)' already defined -- not changed on input line \d+\.$")
FORBIDDEN_IN_PDF = {
    "date or document identifier": re.compile(rb"/CreationDate|/ModDate|/ID\s*\["),
    "absolute file-system path": re.compile(rb"[A-Za-z]:[\\/](?:Users|Documents and Settings)[\\/]|/(?:home|Users)/[A-Za-z0-9._-]+/"),
    "session identifier": re.compile(rb"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"),
}


def _run(cmd: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, errors="replace")


def _warnings(log: str) -> list[str]:
    """LaTeX and package warnings of a log file, each re-joined across the 79-column wrap."""
    lines = log.splitlines()
    found = []
    for i, line in enumerate(lines):
        if WARNING.match(line):
            wrapped = len(line) >= 79 and i + 1 < len(lines)
            found.append(line + (lines[i + 1] if wrapped else ""))
    found.extend(re.findall(r"pdfTeX warning[^\n]*", log))
    return found


def _inflate(data: bytes) -> bytes | None:
    try:
        return zlib.decompress(data)
    except zlib.error:
        return None


def _pdf_blobs(raw: bytes) -> list[bytes]:
    """The file itself and every Flate stream in it, decoded."""
    streams = (_inflate(m.group(1)) for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", raw, re.S))
    return [raw, *(s for s in streams if s is not None)]


def _notice_problems(notices: list[str]) -> list[str]:
    """The cryptocode notices are allowed once per counter name, whatever line number they report."""
    names = [KNOWN_NOTICE.match(w).group(1) for w in notices]
    problems = [f"the cryptocode notice for the counter {n} occurs {names.count(n)} times" for n in sorted(set(names)) if names.count(n) > 1]
    if len(names) > 4:
        problems.append(f"{len(names)} cryptocode notices, at most 4 are allowed")
    return problems


def _notice_self_test() -> bool:
    """In memory: the four distinct counters pass, and one counter reported at two line numbers fails."""
    line = "LaTeX Warning: Command `\\theH{}' already defined -- not changed on input line {}."
    distinct = [line.format(name, 100 + i) for i, name in enumerate(("@pclinenumber", "pclinenumber", "pcgamecounter", "pcrlinenumber"))]
    duplicate = [line.format("pcgamecounter", 120), line.format("pcgamecounter", 121)]
    recognized = all(KNOWN_NOTICE.match(w) for w in distinct + duplicate)
    return recognized and not _notice_problems(distinct) and bool(_notice_problems(duplicate))


def _number_gate() -> bool:
    res = subprocess.run([sys.executable, "-B", str(HERE / "verify_paper_numbers.py")], capture_output=True, text=True, errors="replace")
    for line in res.stdout.strip().splitlines():
        print(f"  {line}")
    return res.returncode == 0


def build(lang: str, log_dir: Path | None, publish: bool) -> int:
    job = ROOTS[lang]
    is_en = lang == "en"
    problems: list[str] = []

    if is_en:
        print("number gate")
        if not _number_gate():
            problems.append("verify_paper_numbers.py failed")
        notice_rule = _notice_self_test()
        if not notice_rule:
            problems.append("the self-test of the cryptocode notice rule failed")
    else:
        notice_rule = True

    tmp = Path(tempfile.mkdtemp(prefix="inkpool_paper_"))
    env = dict(os.environ)
    sep = os.pathsep
    env["BIBINPUTS"] = f"{HERE}{sep}{env.get('BIBINPUTS', '')}"
    env["BSTINPUTS"] = f"{HERE}{sep}{env.get('BSTINPUTS', '')}"
    if not is_en:
        env["SOURCE_DATE_EPOCH"] = "0"
        env["FORCE_SOURCE_DATE"] = "1"
    engine = "pdflatex" if is_en else "xelatex"
    latex = [engine, "-interaction=nonstopmode", "-halt-on-error", f"-output-directory={tmp}", f"{job}.tex"]
    aux, pdf = tmp / f"{job}.aux", tmp / f"{job}.pdf"
    try:
        init_steps = (
            ((latex, HERE), (["bibtex", f"--include-directory={HERE}", job], tmp), (latex, HERE))
            if is_en
            else ((latex, HERE), (latex, HERE))
        )
        for cmd, cwd in init_steps:
            res = _run(cmd, cwd, env)
            if res.returncode != 0:
                tail = "\n".join((res.stdout + res.stderr).splitlines()[-40:])
                print(f"[FAIL] {cmd[0]} exited with status {res.returncode}\n{tail}")
                return 1
        # Re-run LaTeX until the .aux file written by a pass equals the one it read.
        passes, settled = 2, False
        while not settled and passes < MAX_LATEX_PASSES:
            before = aux.read_bytes()
            res = _run(latex, HERE, env)
            passes += 1
            if res.returncode != 0:
                tail = "\n".join((res.stdout + res.stderr).splitlines()[-40:])
                print(f"[FAIL] {engine} exited with status {res.returncode}\n{tail}")
                return 1
            settled = aux.read_bytes() == before
        log = (tmp / f"{job}.log").read_text(encoding="utf-8", errors="replace")
        blg = (tmp / f"{job}.blg").read_text(encoding="utf-8", errors="replace") if is_en else ""
        flat = log.replace("\n", "")
        if not settled or RERUN.search(flat):
            problems.append(f"cross-references did not settle within {MAX_LATEX_PASSES} passes")
        # one further pass must reproduce the PDF byte for byte
        first = pdf.read_bytes()
        res = _run(latex, HERE, env)
        reproducible = res.returncode == 0 and pdf.read_bytes() == first
        if not reproducible:
            problems.append("a further LaTeX pass does not reproduce the PDF byte for byte")

        overfull_h = re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log)
        overfull_v = re.findall(r"Overfull \\vbox \(([0-9.]+)pt too high\)", log)
        underfull_v = len(re.findall(r"Underfull \\vbox", log))
        undefined = sorted(set(re.findall(r"(?:Reference|Citation) `([^']+)' on page", flat)))
        multiply = sorted(set(re.findall(r"Label `([^']+)' multiply defined", flat)))
        bib_warn = [ln for ln in blg.splitlines() if ln.startswith("Warning--")] if is_en else []
        warnings = _warnings(log)
        notices = [w for w in warnings if is_en and KNOWN_NOTICE.match(w)]
        other = [w for w in warnings if not (is_en and KNOWN_NOTICE.match(w))]
        notice_problems = _notice_problems(notices) if is_en else []
        bib_keys = set(re.findall(r"^@\w+\{([^,\s]+),", (HERE / "references.bib").read_text(encoding="utf-8"), re.M)) if is_en else set()
        cited = set(re.findall(r"\\bibcite\{([^}]+)\}", aux.read_text(encoding="utf-8", errors="replace"))) if is_en else set()
        uncited = sorted(bib_keys - cited) if is_en else []
        pages = re.search(r"Output written on .*?\((\d+) pages?", flat)
        blobs = _pdf_blobs(first)
        pdf_rules = FORBIDDEN_IN_PDF if is_en else {
            "non-epoch date": re.compile(rb"/(?:CreationDate|ModDate)\s*\((?!D:19700101000000Z)"),
            "absolute file-system path": FORBIDDEN_IN_PDF["absolute file-system path"],
            "session identifier": FORBIDDEN_IN_PDF["session identifier"],
        }
        forbidden = [name for name, pattern in pdf_rules.items() if any(pattern.search(b) for b in blobs)]

        if overfull_h:
            problems.append(f"{len(overfull_h)} overfull hbox(es), widest {max(map(float, overfull_h)):.1f}pt")
        if overfull_v:
            problems.append(f"{len(overfull_v)} overfull vbox(es), highest {max(map(float, overfull_v)):.1f}pt")
        if undefined:
            problems.append(f"undefined references or citations: {undefined}")
        if multiply:
            problems.append(f"multiply defined labels: {multiply}")
        if bib_warn:
            problems.append(f"{len(bib_warn)} BibTeX warning(s)")
        if uncited:
            problems.append(f"{len(uncited)} entries of references.bib are not cited: {uncited}")
        if other:
            problems.append(f"{len(other)} LaTeX or package warning(s) outside the known notices")
        problems.extend(notice_problems)
        if forbidden:
            problems.append(f"the PDF contains: {', '.join(forbidden)}")

        if log_dir is not None:
            log_dir.mkdir(parents=True, exist_ok=True)
            for ext in (("log", "blg") if is_en else ("log",)):
                shutil.copyfile(tmp / f"{job}.{ext}", log_dir / f"{job}.{ext}")
        print(f"{job}: {pages.group(1) if pages else '?'} pages, {passes} LaTeX passes")
        print(f"  cross-references     : {'stable (.aux identical in two passes)' if settled else 'NOT stable'}")
        print(f"  overfull hboxes      : {len(overfull_h)}")
        print(f"  overfull vboxes      : {len(overfull_v)}   (underfull vboxes, not gated: {underfull_v})")
        print(f"  undefined refs/cites : {len(undefined)}")
        print(f"  duplicate labels     : {len(multiply)}")
        print(f"  bibtex warnings      : {len(bib_warn)}")
        print(f"  bibliography         : {len(bib_keys)} entries, {len(uncited)} uncited")
        counters = len({KNOWN_NOTICE.match(w).group(1) for w in notices})
        print(f"  other warnings       : {len(other)}   (cryptocode notices: {len(notices)} for {counters} distinct counters, each allowed once)")
        print(f"  notice rule          : {'self-test passed (a repeated counter at another line number is rejected)' if notice_rule else 'SELF-TEST FAILED'}")
        for line in [*bib_warn, *other]:
            print(f"    {line}")
        print(f"  further pass         : {'byte-identical PDF' if reproducible else 'PDF DIFFERS'}")
        print(f"  PDF hygiene          : {'no date, identifier or path' if not forbidden else 'FAILED'}")
        if problems:
            for msg in problems:
                print(f"  [FAIL] {msg}")
            print("[FAIL] the PDF was not published")
            return 1
        target = HERE / f"{job}.pdf"
        unchanged = target.exists() and target.read_bytes() == first
        if publish:
            handle, staged = tempfile.mkstemp(dir=HERE, prefix=f".{job}.", suffix=".staged")
            try:
                with os.fdopen(handle, "wb") as fh:
                    fh.write(first)
                os.replace(staged, target)  # atomic within one directory
            finally:
                if os.path.exists(staged):
                    os.remove(staged)
            print(f"[PASS] verified build published as {target.name} ({len(first)} bytes, {'identical to the previous file' if unchanged else 'replaces the previous file'})")
        else:
            print(f"[PASS] verified build ({len(first)} bytes, {'identical to' if unchanged else 'differs from'} the published {target.name}); nothing published")
        return 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--lang", choices=sorted(ROOTS), default="en")
    ap.add_argument("--figures", action="store_true", help="run figures/make_figures.py before building")
    ap.add_argument("--log-dir", type=Path, default=None, help="directory (outside the repository) for .log/.blg copies")
    ap.add_argument("--no-publish", action="store_true", help="validate without replacing the published PDF")
    args = ap.parse_args()
    if args.figures:
        res = subprocess.run([sys.executable, "-B", str(HERE / "figures" / "make_figures.py")], cwd=HERE / "figures")
        if res.returncode != 0:
            return res.returncode
    return build(args.lang, args.log_dir, publish=not args.no_publish)


if __name__ == "__main__":
    sys.exit(main())

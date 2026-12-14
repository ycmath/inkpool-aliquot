#!/usr/bin/env python3
"""Reproducible vector figures for the InkPool / Aliquot monograph.

Every plotted number is read from the byte-verified JSON ledgers under
``results/``; nothing is typed in by hand.  The script has two modes:

    python make_figures.py                # rebuild figure_data.json + all PDFs
    python make_figures.py --verify-only  # recompute the plotted series from the
                                          # ledgers, compare them with the committed
                                          # figure_data.json, and check that every
                                          # figure PDF was rendered from that file
                                          # (no files written)

Rendering uses matplotlib's ``pgf`` backend with pdfLaTeX and the same
``newtxtext``/``newtxmath`` fonts as the manuscript.  Every figure is saved on a
canvas whose width equals the text width of the paper, so ``\\includegraphics``
does not rescale it and the lettering keeps its nominal size (8 pt or more).
Each PDF records its figure name, the SHA-256 digest of its own plotted series and the digest of
``figure_data.json`` in its metadata.  ``--verify-only`` rejects a PDF that carries any other stamp,
and an in-memory self-test exchanges every pair of figure files and requires each exchange to fail.
Pass ``--no-tex`` to fall back to matplotlib's built-in STIX fonts on hosts
without a TeX installation.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import re
import sys
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
RESULTS = REPO / "results"
DATA_JSON = HERE / "figure_data.json"

TEXT_WIDTH_IN = 145.0 / 25.4  # text width of the manuscript; figures are included at scale 1
LABEL_PT = 8.0  # smallest lettering in any figure

# --------------------------------------------------------------------------
# Palette.  The three hues were checked with a CVD validator (all pairs,
# light surface): worst deuteranopia dE 12.6, worst normal-vision dE 27.1.
# Identity is never carried by colour alone: every series also has its own
# marker shape and a direct label.
# --------------------------------------------------------------------------
BLUE = "#1b64be"
ORANGE = "#f47230"
AQUA = "#00b894"
GREY = "#8a8a8a"
INK = "#191919"
INK2 = "#4d4d4d"
GRID = "#e7e7e7"
AXIS = "#9a9a9a"
CRIT = "#dc3c3d"


# --------------------------------------------------------------------------
# Ledger access
# --------------------------------------------------------------------------
def _load(name: str) -> dict:
    with open(RESULTS / name, encoding="utf-8") as fh:
        return json.load(fh)


def _entry(matrix: dict, name: str, contains: str | None = None) -> dict:
    """Return the unique ledger entry whose key starts with ``name`` followed by
    end-of-string or `` (``; ``contains`` disambiguates repeated names."""
    hits = [
        k
        for k in matrix
        if (k == name or k.startswith(name + " ("))
        and (contains is None or contains in k)
    ]
    if len(hits) != 1:
        raise KeyError(f"{name!r} / {contains!r}: expected one ledger key, got {hits}")
    return matrix[hits[0]]


def collect() -> dict:
    """Extract every plotted series from the ledgers."""
    p5 = _load("phase5_comparison_matrix.json")
    p6 = _load("phase6_frontier_matrix.json")
    p7 = _load("phase7_breakthrough_matrix.json")
    p8 = _load("phase8_breakthrough_matrix.json")
    sigm = p5["signature_comparison_matrix"]
    kemm = p5["kem_comparison_matrix"]
    priv = p5["privacy_and_horizon_comparison_matrix"]
    out: dict = {}

    # ---- Figure: signature size versus signing time -----------------------
    def sig(name: str, label: str, group: str) -> dict:
        e = _entry(sigm, name)
        lat = e["rust_ct_latency_ms"]
        trials = lat["correctness_trials"].split("/")[1]
        return {
            "ledger_name": name,
            "label": label,
            "group": group,
            "sig_bytes": e["sizes_bytes"]["signature_bytes"],
            "sign_mean_ms": lat["sign_mean_ms"],
            "trials": int(trials),
        }

    p8_sigs = p8["track_p8_streaming_and_hardening"]["signature_profiles"]

    def sig8(name: str, label: str, group: str) -> dict:
        e = p8_sigs[name]
        return {
            "ledger_name": name,
            "label": label,
            "group": group,
            "sig_bytes": e["sig_bytes"],
            "sign_mean_ms": e["after_sign_ms"],
            "trials": 3,
        }

    mr4_v7 = p7["track_7e_cryptanalysis_and_hardened_profiles"]["mr4_v7_cat1_turbo"]
    floors = p5["phase5_redteam_and_referee_audit_ledger"][
        "theorem_p5_5a1_universal_floor_verification"
    ]
    arb_floors = p8["track_p8_signature_theory"]["random_subtree_pruning_and_dp"][
        "arbitrary_partition_floors"
    ]
    out["sig_pareto"] = {
        "points": [
            sig("InkPool-v5-MR4-Turbo-128", "MR4-Turbo (25x25)", "merged"),
            sig("InkPool-v5-MQ16-Turbo-128", "MQ16-Turbo", "merged"),
            sig("InkPool-v5-MQ2-Turbo-128", "MQ2-Turbo", "merged"),
            sig("InkPool-v5-TCitH-Turbo-128", "TCitH-Turbo", "tcith"),
            sig("InkPool-v5-TCitH-Compact-128", "TCitH-Compact", "tcith"),
            sig("InkPool-v5-MQ2-FloorBreaker-128", "FloorBreaker", "tcith"),
            sig("InkPool-Rank-VOLE-Sign-128", "P3 Rank-VOLE", "earlier"),
            sig("InkPool-v4-MQ2-VOLE-Sign-128", "P4 MQ2", "earlier"),
            sig("InkPool-v4-MQ2-VOLE-Sign-128xs", "P4 MQ2-xs", "earlier"),
            sig("InkPool-v4-MQ16-VOLE-Sign-128", "P4 MQ16", "earlier"),
            sig("InkPool-v4-MR4-VOLE-Sign-128", "P4 MR4", "earlier"),
            {
                "ledger_name": "InkPool-v7-MR4-Cat1-Turbo",
                "label": "P7 MR4-v7 (28x28)",
                "group": "p7merged",
                "sig_bytes": mr4_v7["sig_bytes"],
                "sign_mean_ms": mr4_v7["rust_sign_mean_ms"],
                "trials": 10,
            },
            sig8("InkPool-v7-MQ2-Merged67-6x19-2116", "M67-6x19 (streamed)", "p8stream"),
            sig8("InkPool-v7-MQ2-7x18-2110", "7x18 (streamed)", "p8stream"),
            sig8("InkPool-v7-MQ2-7x19-2094", "7x19 (streamed)", "p8stream"),
            sig8("InkPool-v7-MQ2-6x20-2088", "6x20 (streamed)", "p8stream"),
            sig8("InkPool-v7-MQ2-6x21-2056", "6x21 (streamed)", "p8stream"),
            sig8("InkPool-v8-MQ2-7x19-T98", "v8 7x19-T98", "p8new"),
            sig8("InkPool-v8-MQ2-6x21-T101", "v8 6x21-T101", "p8new"),
            sig8("InkPool-v8-MQ2-192var", "v8 192var", "p8new"),
        ],
        "ml_dsa_44_sig_bytes": _entry(sigm, "ML-DSA-44")["sizes_bytes"]["signature_bytes"],
        "slh_dsa_128s_sig_bytes": _entry(sigm, "SLH-DSA-SHAKE-128s")["sizes_bytes"][
            "signature_bytes"
        ],
        "floor_L20_w16_arb_bytes": arb_floors["L_le_2_20_w16"]["floor_B"],
        "floor_L20_w16_bytes": floors["l20_w16_universal_tcith_bytes"],
        "floor_L30_w16_bytes": floors["l30_w16_universal_tcith_bytes"],
    }

    # ---- Figure: KEM bandwidth and decapsulation latency ------------------
    def kem(name: str, label: str, group: str, contains: str | None = None) -> dict:
        e = _entry(kemm, name, contains)
        lat = e.get("rust_ct_latency_ms") or {}
        return {
            "ledger_name": name,
            "label": label,
            "group": group,
            "pk_bytes": e["sizes_bytes"]["public_key_bytes"],
            "ct_bytes": e["sizes_bytes"]["ciphertext_bytes"],
            "decaps_mean_ms": lat.get("decaps_mean_ms"),
        }

    cat1 = p6["track_h2_4_cat1_dual_kem_and_h2_1_falsification"]["cat1_dual_profiles"]
    b7_kems = _load("phase7_breakthrough_benchmarks.json")["track_7e_hardened_kems"]

    def kem6(name: str, label: str) -> dict:
        e = cat1[name]
        return {
            "ledger_name": name,
            "label": label,
            "group": "this",
            "pk_bytes": e["pk_bytes"],
            "ct_bytes": e["ct_bytes"],
            "decaps_mean_ms": e["no_std_rust_latency_ms"]["decaps_ct"]["mean_ms"],
        }

    def kem7(name: str, label: str) -> dict:
        e = b7_kems[name]
        par = e["parity"]
        if "rust_audit" in e:
            dec_ms = round(e["rust_audit"]["decaps"]["mean_us"] / 1000.0, 2)
        else:
            dec_ms = round(e["rust_nostd_audit"]["decaps_ct"]["mean_ms"], 2)
        return {
            "ledger_name": name,
            "label": label,
            "group": "this",
            "pk_bytes": par["pk_bytes"],
            "ct_bytes": par["ct_bytes"],
            "decaps_mean_ms": dec_ms,
        }

    sub30_duals = p8["track_p8_exploratory_sub30kb_dual_kem"]["duals"]

    def kem8_sub30(key: str, label: str) -> dict:
        e = sub30_duals[key]
        return {
            "ledger_name": f"Aliquot-v8-Dual-Sub30KB-{key}",
            "label": label,
            "group": "expl",
            "pk_bytes": e["dual_pk_bytes"],
            "ct_bytes": e["dual_ct_bytes"],
            "decaps_mean_ms": None,
        }

    out["kem_evolution"] = {
        "rows": [
            kem("Aliquot-Dual-KEM-128", "P1 Dual", "earlier"),
            kem("Aliquot-v2-Dual-KEM-128", "P2 v2-Dual", "earlier"),
            kem("Aliquot-v4-Dual-ZeroDFR-KEM-128", "P4 v4-Dual", "earlier", "Primary"),
            kem("Aliquot-v5-Dual-CompactPK-128", "P5.1 CompactPK (Q128)", "earlier"),
            kem("Aliquot-v5-Dual-Balanced-128", "P5.1 Balanced (Q128)", "earlier"),
            kem6("Aliquot-v6-Dual-Cat1-LowPK", "P6.1 LowPK (Cat-1)"),
            kem6("Aliquot-v6-Dual-Cat1-Balanced", "P6.1 Balanced (Cat-1)"),
            kem7("Aliquot-v7-Dual-Q128-Balanced-Hardened", "P7/8 Hardened Bal (Q128)"),
            kem7("Aliquot-v7-Dual-Cat1-LowPK-Hardened", "P7/8 Hardened LowPK (Cat-1)"),
            kem7("Aliquot-v7-Dual-Cat1-Balanced-Hardened", "P7/8 Hardened Bal (Cat-1)"),
            kem8_sub30("LWR-944", "P8 Sub-30KB 944 (Cat-1 expl.)"),
            kem8_sub30("LWR-912", "P8 Sub-30KB 912 (Cat-1 expl.)"),
            kem("FrodoKEM-640-SHAKE", "FrodoKEM-640", "ref"),
            kem("Orthos-ZeroDFR", "Orthos-ZeroDFR (rings)", "ref"),
            kem("ML-KEM-768", "ML-KEM-768 (ring)", "ref"),
        ]
    }

    # ---- Figure: linkable-ring-signature scaling --------------------------
    h34 = p6["track_h3_4_constant_size_million_member_tensor_lrs"]
    size_rows = [
        {
            "ring_size": r["ring_size"],
            "tensor_compact_bytes": r["sig_bytes_compact_tau7"],
            "tensor_fast_bytes": r["sig_bytes_fast_tau11"],
            "merkle_formula_bytes": r["phase5_merkle_lrs_bytes"],
        }
        for r in h34["scaling_benchmarks_python"]
    ]
    time_rows = []
    for key, e in priv.items():
        if key.startswith("InkPool-LRS-Tensor-128 ("):
            lat = e["rust_ct_latency_ms"]
            time_rows.append(
                {
                    "ring_size": e["ring_size"],
                    "sign_mean_ms": lat["sign_mean_ms"],
                    "verify_mean_ms": lat["verify_mean_ms"],
                    "ring_prepare_ms": lat["ring_prepare_tensor_mean_ms"],
                    "trials": int(lat["correctness_trials"].split("/")[1]),
                }
            )
    time_rows.sort(key=lambda r: r["ring_size"])
    out["lrs_scaling"] = {"size": size_rows, "rust_time": time_rows}

    # ---- Figure: dudect screening -----------------------------------------
    dd = p5["dudect_side_channel_comparison"]
    rec = dd["inkpool_v5_rs_phase51_recorded"]["targets"]
    ind = {
        t["label"]: t["independent_nowrite_abs_t"]
        for t in dd["inkpool_v5_rs_phase51_independent_nowrite"]["targets"]
    }
    noise = p6["track_h4_4_no_std_post_oracle_noise_xx"]
    nrec = noise["dudect_recorded"]["targets"]
    nind = noise["dudect_independent_nowrite"]
    p7_dd = p7["track_7e_cryptanalysis_and_hardened_profiles"]["dudect_constant_time_audit"]["targets"]
    p8_dd = p8["track_p8_streaming_and_hardening"]["security_hardening_gates"]["dudect"]["targets"]
    short = {
        "MQ2-Turbo-128::quicksilver_merged": "MQ2-Turbo QuickSilver core",
        "MQ16-Turbo-128::quicksilver_merged": "MQ16-Turbo QuickSilver core",
        "TCitH-Turbo-128::quicksilver_tcith": "TCitH-Turbo QuickSilver core",
        "MR4::rank_f4_matrix": "MR4 rank function (25x25)",
        "Aliquot-LWR-v5-Bal-128::decaps_ct": "LWR-v5-Bal decapsulation",
        "GabidulinBitSlicedCt<151": "Gabidulin decoder (m=151)",
        "Aliquot-Rank-v5-Bal-128::decaps_ct": "Rank-v5-Bal decapsulation",
        "Aliquot-v5-Dual-Balanced-128::decaps_ct": "v5-Dual-Balanced decapsulation",
        "InkPool-LRS-Tensor-Toy": "LRS-Tensor signing (toy, R=64)",
        "InkPool-Blind-Sign-128::signer_sign_slot_ct": "Blind-Sign signer slot",
        "Aliquot-v6-Dual-Cat1-LowPK::decaps_ct": "v6-Dual-Cat1-LowPK decapsulation",
        "Aliquot-v6-Dual-Cat1-Balanced::decaps_ct": "v6-Dual-Cat1-Balanced decapsulation",
        "MR4-Cat1-Turbo::quicksilver_merged_core_ct": "P7 MR4-v7 QuickSilver core",
        "MR4-Cat1-Turbo::rank_f4_matrix": "P7 MR4-v7 rank function (28x28)",
        "Aliquot-Rank-v7-Bal-Lane4::decaps_ct": "P7 Rank-v7-Bal-Lane4 decapsulation",
        "Phase7E Aliquot-v7-Dual-Q128-Balanced-Hardened::decaps_ct": "P7 v7-Dual-Q128 decapsulation",
        "Phase7E GabidulinBitSlicedCt<173": "P7 Gabidulin decoder (m=173)",
        "Aliquot-v7-Dual-Cat1-LowPK-Hardened::decaps_ct": "P7 v7-Dual-Cat1-LowPK decapsulation",
        "Aliquot-v7-Dual-Cat1-Balanced-Hardened::decaps_ct": "P7 v7-Dual-Cat1-Bal decapsulation",
        "decaps_v8_ct": "P8 v8-Dual-Q128 full-CT decapsulation",
        "sample_fixed_histogram_l1_shell_ct_192bit": "P8 192-bit LWR sort (944-dim)",
        "Phase8 S3-A9 GabidulinBitSlicedCt<173": "P8 Gabidulin decoder (m=173, <255)",
        "InkPool-v8-MQ2-192var": "P8 MQ2-192var QuickSilver core",
    }

    def short_label(label: str) -> str:
        hits = [v for k, v in short.items() if k in label]
        if len(hits) != 1:
            raise KeyError(f"dudect label not mapped uniquely: {label!r}")
        return hits[0]

    rows = [
        {
            "ledger_label": t["label"],
            "label": short_label(t["label"]),
            "executions": t["total_measurements"],
            "recorded_abs_t": t["welch_abs_t"],
            "second_run_abs_t": ind[t["label"]],
        }
        for t in rec
    ]
    n_ind = [nind["lowpk_nowrite_abs_t"], nind["balanced_nowrite_abs_t"]]
    for t, it in zip(nrec, n_ind, strict=True):
        rows.append(
            {
                "ledger_label": t["label"],
                "label": short_label(t["label"]),
                "executions": t["total_measurements"],
                "recorded_abs_t": t["welch_abs_t"],
                "second_run_abs_t": it,
            }
        )
    rows.extend(
        {
            "ledger_label": t["label"],
            "label": short_label(t["label"]),
            "executions": t["total_measurements"],
            "recorded_abs_t": t["welch_abs_t"],
            "second_run_abs_t": None,
        }
        for t in (*p7_dd, *p8_dd)
    )
    out["dudect"] = {
        "threshold_abs_t": dd["inkpool_v5_rs_phase51_recorded"]["threshold_abs_t"],
        "rows": rows,
    }
    return out


# --------------------------------------------------------------------------
# Rendering
# --------------------------------------------------------------------------
def _setup(use_tex: bool):
    import matplotlib

    matplotlib.use("pgf" if use_tex else "pdf")
    import matplotlib.pyplot as plt

    rc = {
        "font.size": LABEL_PT,
        "axes.labelsize": 8.5,
        "axes.titlesize": 8.5,
        "xtick.labelsize": LABEL_PT,
        "ytick.labelsize": LABEL_PT,
        "legend.fontsize": LABEL_PT,
        "axes.linewidth": 0.5,
        "axes.edgecolor": AXIS,
        "axes.labelcolor": INK,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.axisbelow": True,
        "axes.grid": True,
        "grid.color": GRID,
        "grid.linewidth": 0.5,
        "grid.linestyle": "-",
        "xtick.color": INK2,
        "ytick.color": INK2,
        "xtick.major.width": 0.5,
        "ytick.major.width": 0.5,
        "xtick.minor.width": 0.35,
        "ytick.minor.width": 0.35,
        "xtick.major.size": 2.5,
        "ytick.major.size": 2.5,
        "xtick.minor.size": 1.5,
        "ytick.minor.size": 1.5,
        "lines.linewidth": 1.1,
        "lines.markersize": 4.6,
        "legend.frameon": False,
        "legend.handlelength": 1.6,
        "legend.borderaxespad": 0.2,
        "figure.dpi": 150,
        "figure.constrained_layout.use": True,
        "figure.constrained_layout.h_pad": 0.02,
        "figure.constrained_layout.w_pad": 0.02,
        "savefig.bbox": "standard",
        "savefig.pad_inches": 0.0,
    }
    if use_tex:
        rc.update(
            {
                "pgf.texsystem": "pdflatex",
                "pgf.rcfonts": False,
                "text.usetex": True,
                "font.family": "serif",
                "pgf.preamble": "\n".join(
                    [
                        r"\usepackage[T1]{fontenc}",
                        r"\usepackage{newtxtext}",
                        r"\usepackage[varvw]{newtxmath}",
                        r"\pdfinfoomitdate=1 \pdftrailerid{} \pdfsuppressptexinfo=-1",
                    ]
                ),
            }
        )
    else:
        rc.update({"font.family": "STIXGeneral", "mathtext.fontset": "stix"})
    plt.rcParams.update(rc)
    return plt


def _data_digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _series_digest(data: dict, name: str) -> str:
    """Digest of the series plotted in one figure, in canonical JSON."""
    canonical = json.dumps(data[name], sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _stamp(name: str, data: dict, digest: str) -> str:
    """Identity of one figure file: its name, the digest of its own series and that of figure_data.json.
    Underscores are written as hyphens, because the PDF metadata path of the pgf backend drops them."""
    return f"figure {name.replace('_', '-')}; series-sha256 {_series_digest(data, name)}; figure-data-sha256 {digest}"


def _save(fig, name: str, stamp: str) -> None:
    fig.savefig(
        HERE / name,
        metadata={
            "CreationDate": None,
            "ModDate": None,
            "Creator": "InkPool/Aliquot figure script",
            "Producer": None,
            "Subject": stamp,
        },
    )


def _inflate(data: bytes) -> bytes:
    """Flate-decoded stream data; empty if the data is not a Flate stream."""
    try:
        return zlib.decompress(data)
    except zlib.error:
        return b""


_PDF_ESCAPES = {b"n": b"\n", b"r": b"\r", b"t": b"\t", b"b": b"\b", b"f": b"\f", b"(": b"(", b")": b")", b"\\": b"\\"}


def _pdf_text(data: bytes) -> str:
    """A PDF text string: UTF-16BE if it starts with a byte-order mark, PDFDocEncoding (ASCII here) otherwise."""
    return data[2:].decode("utf-16-be") if data.startswith(b"\xfe\xff") else data.decode("latin-1")


def _pdf_literal(body: bytes) -> str:
    """Decode the body of a PDF literal string ``(...)``, including octal and backslash escapes."""
    out = bytearray()
    i = 0
    while i < len(body):
        if body[i : i + 1] != b"\\":
            out += body[i : i + 1]
            i += 1
            continue
        octal = re.match(rb"[0-7]{1,3}", body[i + 1 : i + 4])
        if octal:
            out.append(int(octal.group(0), 8) & 0xFF)
            i += 1 + len(octal.group(0))
        else:
            out += _PDF_ESCAPES.get(body[i + 1 : i + 2], b"")
            i += 2
    return _pdf_text(bytes(out))


def _pdf_subjects(raw: bytes) -> list[str]:
    """The decoded /Subject entries of a PDF, in clear or inside Flate-compressed object streams."""
    blobs = [raw, *(_inflate(m.group(1)) for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", raw, re.S))]
    found = [_pdf_literal(m.group(1)) for blob in blobs for m in re.finditer(rb"/Subject\s*\(((?:\\.|[^\\)])*)\)", blob, re.S)]
    found += [_pdf_text(bytes.fromhex(m.group(1).decode())) for blob in blobs for m in re.finditer(rb"/Subject\s*<([0-9A-Fa-f\s]*)>", blob)]
    return found


def _figure_problems(pdfs: dict[str, bytes], data: dict, digest: str) -> list[str]:
    """Each figure file must carry exactly the stamp of its own figure."""
    problems = []
    for name in FIGURES:
        raw = pdfs.get(name)
        if raw is None:
            problems.append(f"fig_{name}.pdf is missing")
            continue
        subjects = set(_pdf_subjects(raw))
        if subjects != {_stamp(name, data, digest)}:
            found = "; ".join(sorted(s[:24] for s in subjects)) or "no stamp"
            problems.append(f"fig_{name}.pdf does not carry the stamp of figure {name} (found: {found})")
    return problems


def _exchange_self_test(pdfs: dict[str, bytes], data: dict, digest: str) -> tuple[int, list[str]]:
    """Exchanging any two figure files in memory must be rejected.  Returns the number of pairs and the accepted ones."""
    pairs = list(itertools.combinations(sorted(pdfs), 2))
    accepted = [f"{a} <-> {b}" for a, b in pairs if not _figure_problems({**pdfs, a: pdfs[b], b: pdfs[a]}, data, digest)]
    return len(pairs), accepted


def _fmt_int(v: float) -> str:
    return f"{round(v):,}".replace(",", "{,}")


def fig_sig_pareto(plt, d: dict, stamp: str) -> None:
    fig, ax = plt.subplots(figsize=(TEXT_WIDTH_IN, 3.90))
    ax.set_xscale("log")
    ax.set_xlim(4.5, 4.2e5)
    ax.set_ylim(1780, 3230)
    ax.set_xlabel("Mean signing time, constant-time Rust reference (ms, log scale)")
    ax.set_ylabel("Signature size (bytes)")
    ax.set_xticks([10, 100, 1000, 10000, 100000])
    ax.set_xticklabels(["10", "100", r"1{,}000", r"10{,}000", r"100{,}000"])
    ax.set_yticks([1800, 2000, 2200, 2400, 2600, 2800, 3000])
    ax.set_yticklabels([_fmt_int(v) for v in ax.get_yticks()])
    ax.grid(True, which="major")
    ax.grid(False, which="minor")

    # reference levels (text stays in the text ink; the line carries identity)
    refs = [
        (d["ml_dsa_44_sig_bytes"], ORANGE, (0, (4, 2)), "ML-DSA-44", 4.2e5, "right", "bottom", -2, 2.2),
        (d["floor_L20_w16_arb_bytes"], AQUA, (0, (2, 1.5)), r"arb.\ pruning floor, $L\le 2^{20}$", 5.2, "left", "bottom", 2, 2.0),
        (d["floor_L20_w16_bytes"], INK2, (0, (5, 1.5, 1, 1.5)), r"tree floor, $L\le 2^{20}$", 5.2, "left", "top", 2, -2.0),
        (d["floor_L30_w16_bytes"], INK2, (0, (1, 1.5)), r"tree floor, $L\le 2^{30}$", 5.2, "left", "top", 2, -2.4),
    ]
    for y, col, ls, text, xpos, ha, va, dx, dy in refs:
        ax.axhline(y, color=col, lw=0.8, ls=ls, zorder=1)
        ax.annotate(
            f"{text}: {_fmt_int(y)} B",
            xy=(xpos, y),
            xytext=(dx, dy),
            textcoords="offset points",
            ha=ha,
            va=va,
            fontsize=LABEL_PT,
            color=INK,
        )

    # non-dominated frontier over all plotted implementations
    pts = sorted(d["points"], key=lambda p: p["sign_mean_ms"])
    front, best = [], math.inf
    for p in pts:
        if p["sig_bytes"] < best:
            best = p["sig_bytes"]
            front.append(p)
    fx = [p["sign_mean_ms"] for p in front] + [4.2e5]
    fy = [p["sig_bytes"] for p in front] + [front[-1]["sig_bytes"]]
    ax.step(fx, fy, where="post", color=BLUE, lw=0.7, alpha=0.55, zorder=2)

    style = {
        "merged": {"marker": "o", "color": BLUE, "label": "P5.1 merged engine (144-bit check)"},
        "tcith": {"marker": "D", "color": BLUE, "label": "P5.1 unmerged engine"},
        "p7merged": {"marker": "o", "color": AQUA, "label": "P7 hardened MinRank (28x28)"},
        "p8stream": {"marker": "^", "color": AQUA, "label": r"P8 streamed P7 ($<200$ KiB RSS)"},
        "p8new": {"marker": "v", "color": ORANGE, "label": r"P8 new streaming profiles ($<200$ KiB RSS)"},
        "earlier": {"marker": "s", "color": GREY, "label": "earlier phases (3 and 4)"},
    }
    for group, st in style.items():
        xs = [p["sign_mean_ms"] for p in d["points"] if p["group"] == group]
        ys = [p["sig_bytes"] for p in d["points"] if p["group"] == group]
        ms = 4.4 if st["marker"] == "D" else 5.0
        ax.plot(
            xs,
            ys,
            ls="none",
            marker=st["marker"],
            ms=ms,
            mfc=st["color"],
            mec="white",
            mew=0.7,
            label=st["label"],
            zorder=4,
        )

    offsets = {
        "MR4-Turbo (25x25)": (-2, 16, "left", "bottom", False),
        "MQ16-Turbo": (-6, 0, "right", "center", False),
        "MQ2-Turbo": (-5, -5, "right", "top", False),
        "TCitH-Turbo": (6, 4, "left", "bottom", False),
        "TCitH-Compact": (-7, 0, "right", "center", False),
        "FloorBreaker": (24, 34, "left", "bottom", True),
        "P3 Rank-VOLE": (6, 0, "left", "center", False),
        "P4 MQ2": (6, 4, "left", "bottom", False),
        "P4 MQ2-xs": (6, 6, "left", "bottom", False),
        "P4 MQ16": (-6, 6, "right", "bottom", False),
        "P4 MR4": (6, 2, "left", "center", False),
        "P7 MR4-v7 (28x28)": (7, 0, "left", "center", False),
        "M67-6x19 (streamed)": (34, 21, "left", "bottom", True),
        "7x18 (streamed)": (-8, 2, "right", "center", False),
        "7x19 (streamed)": (-18, -41, "right", "center", True),
        "6x20 (streamed)": (40, -2, "left", "center", True),
        "6x21 (streamed)": (24, -35, "left", "center", True),
        "v8 7x19-T98": (16, 46, "left", "bottom", True),
        "v8 6x21-T101": (0, -40, "center", "center", True),
        "v8 192var": (30, 10, "left", "bottom", True),
    }
    for p in d["points"]:
        dx, dy, ha, va, use_arrow = offsets[p["label"]]
        ann_kw = (
            {"arrowprops": {"arrowstyle": "-", "color": AXIS, "lw": 0.5, "shrinkA": 0, "shrinkB": 3.2}}
            if use_arrow
            else {}
        )
        ax.annotate(
            p["label"],
            xy=(p["sign_mean_ms"], p["sig_bytes"]),
            xytext=(dx, dy),
            textcoords="offset points",
            ha=ha,
            va=va,
            fontsize=LABEL_PT,
            color=INK if p["group"] != "earlier" else INK2,
            bbox={"boxstyle": "square,pad=0.08", "fc": "white", "ec": "none", "alpha": 0.95},
            zorder=5,
            **ann_kw,
        )
    ax.legend(loc="upper right", bbox_to_anchor=(1.0, 1.0), handletextpad=0.3)
    _save(fig, "fig_sig_pareto.pdf", stamp)
    plt.close(fig)


def fig_kem_evolution(plt, d: dict, stamp: str) -> None:
    rows = d["rows"]
    n = len(rows)
    ys = list(range(n, 0, -1))
    fig = plt.figure(figsize=(TEXT_WIDTH_IN, 3.95))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.30, 0.42, 1.0], wspace=0.0)
    a = fig.add_subplot(gs[0])
    tot = fig.add_subplot(gs[1], sharey=a)
    b = fig.add_subplot(gs[2], sharey=a)
    col = {"earlier": GREY, "this": BLUE, "expl": AQUA, "ref": ORANGE}

    # the axes span the measurements; the totals have their own aligned column
    a.set_xscale("log")
    a.set_xlim(700, 1.1e6)
    a.set_xlabel("Bytes (log scale)")
    a.set_title("(a) public key and ciphertext", loc="left", pad=4)
    b.set_xscale("log")
    b.set_xlim(0.5, 2.0e4)
    b.set_xlabel("Mean decapsulation time (ms, log)")
    b.set_title("(b) decapsulation time", loc="left", pad=4, x=0.06)
    for ax in (a, b):
        ax.grid(True, axis="x", which="major")
        ax.grid(False, axis="y")
        ax.grid(False, which="minor")
        ax.tick_params(axis="y", length=0)
    a.set_ylim(0.4, n + 0.6)
    a.set_yticks(ys)
    a.set_yticklabels([r["label"] for r in rows])
    for lab, r in zip(a.get_yticklabels(), rows, strict=True):
        lab.set_color(INK if r["group"] != "earlier" else INK2)
    b.tick_params(axis="y", labelleft=False)
    a.set_xticks([1e3, 1e4, 1e5, 1e6])
    a.set_xticklabels(["1 kB", "10 kB", "100 kB", "1 MB"])
    b.set_xticks([1, 10, 100, 1000])
    b.set_xticklabels(["1", "10", "100", r"1{,}000"])

    tot.set_xlim(0, 1)
    tot.axis("off")
    tot.set_title("PK + CT, bytes", loc="right", pad=4, color=INK2)

    for y, r in zip(ys, rows, strict=True):
        c = col[r["group"]]
        lo, hi = sorted((r["pk_bytes"], r["ct_bytes"]))
        a.plot([lo, hi], [y, y], color=c, lw=0.9, zorder=2, solid_capstyle="round")
        a.plot(r["pk_bytes"], y, marker="o", ms=4.6, mfc=c, mec="white", mew=0.7, zorder=4, ls="none")
        a.plot(r["ct_bytes"], y, marker="s", ms=4.2, mfc="white", mec=c, mew=1.0, zorder=3, ls="none")
        tot.text(0.97, y, _fmt_int(r["pk_bytes"] + r["ct_bytes"]), ha="right", va="center", fontsize=LABEL_PT, color=INK)
        if r["decaps_mean_ms"] is not None:
            b.plot(r["decaps_mean_ms"], y, marker="o", ms=4.6, mfc=c, mec="white", mew=0.7, zorder=4, ls="none")
            v = r["decaps_mean_ms"]
            txt = f"{v:.2f}" if v < 100 else _fmt_int(v)
            b.annotate(txt, xy=(v, y), xytext=(6, 0), textcoords="offset points", ha="left", va="center", fontsize=LABEL_PT, color=INK)
        else:
            b.annotate("not measured here", xy=(0.62, y), ha="left", va="center", fontsize=LABEL_PT, color=INK2, style="italic")
    # separator between the suite and the external references
    n_ref = sum(1 for r in rows if r["group"] == "ref")
    for ax in (a, b):
        ax.axhline(n_ref + 0.5, color=AXIS, lw=0.5, zorder=1)
    from matplotlib.lines import Line2D

    handles = [
        Line2D([], [], marker="o", ls="none", ms=4.6, mfc=INK2, mec="white", mew=0.7, label="public key"),
        Line2D([], [], marker="s", ls="none", ms=4.2, mfc="white", mec=INK2, mew=1.0, label="ciphertext"),
    ]
    a.legend(handles=handles, loc="upper left", bbox_to_anchor=(0.0, 0.99), ncol=1, handletextpad=0.2)
    _save(fig, "fig_kem_evolution.pdf", stamp)
    plt.close(fig)


def fig_lrs_scaling(plt, d: dict, stamp: str) -> None:
    fig, (a, b) = plt.subplots(1, 2, figsize=(TEXT_WIDTH_IN, 2.75), gridspec_kw={"wspace": 0.06})
    size = d["size"]
    xs = [r["ring_size"] for r in size]
    a.set_xscale("log", base=2)
    a.set_xlim(1.6, 2**21.3)
    a.set_ylim(0, 58000)
    ticks = [2, 2**5, 2**10, 2**15, 2**20]
    a.set_xticks(ticks)
    a.set_xticklabels([r"$2$", r"$2^{5}$", r"$2^{10}$", r"$2^{15}$", r"$2^{20}$"])
    a.set_yticks([0, 10000, 20000, 30000, 40000, 50000])
    a.set_yticklabels(["0", "10 kB", "20 kB", "30 kB", "40 kB", "50 kB"])
    a.set_xlabel("Ring size $R$")
    a.set_ylabel("Signature size")
    a.set_title("(a) signature size", loc="left", pad=4)
    a.grid(False, which="minor")
    a.plot(
        xs,
        [r["merkle_formula_bytes"] for r in size],
        color=GREY,
        ls=(0, (4, 2)),
        lw=1.0,
        marker="s",
        ms=3.4,
        mfc="white",
        mec=GREY,
        mew=0.9,
        zorder=3,
    )
    a.plot(
        xs,
        [r["tensor_compact_bytes"] for r in size],
        color=BLUE,
        marker="o",
        ms=4.2,
        mec="white",
        mew=0.6,
        zorder=5,
    )
    last = size[-1]
    # both labels sit in regions that neither curve crosses
    a.annotate(
        f"Merkle comparator, formula-derived:\n{_fmt_int(last['merkle_formula_bytes'])} B at $R=2^{{20}}$",
        xy=(0.03, 0.97),
        xycoords="axes fraction",
        ha="left",
        va="top",
        fontsize=LABEL_PT,
        color=INK2,
        linespacing=1.15,
    )
    a.annotate(
        rf"LRS-Tensor: {_fmt_int(last['tensor_compact_bytes'])} B for all $R\le 2^{{20}}$",
        xy=(2**21.0, last["tensor_compact_bytes"]),
        xytext=(0, 5),
        textcoords="offset points",
        ha="right",
        va="bottom",
        fontsize=LABEL_PT,
        color=INK,
    )

    t = d["rust_time"]
    xt = [r["ring_size"] for r in t]
    b.set_xscale("log", base=2)
    b.set_yscale("log")
    b.set_xlim(2**2, 2**21.3)
    b.set_ylim(2e-3, 2e4)
    b.set_xticks([2**3, 2**6, 2**10, 2**15, 2**20])
    b.set_xticklabels([r"$2^{3}$", r"$2^{6}$", r"$2^{10}$", r"$2^{15}$", r"$2^{20}$"])
    b.set_yticks([1e-2, 1e-1, 1, 10, 100, 1000])
    b.set_yticklabels(["0.01", "0.1", "1", "10", "100", r"1{,}000"])
    b.set_xlabel("Ring size $R$")
    b.set_ylabel("Mean time (ms, log scale)")
    b.set_title("(b) Rust reference timings", loc="left", pad=4)
    b.grid(False, which="minor")
    series = [
        ("sign_mean_ms", BLUE, "o", "sign", 1, (0, 7), "center", "bottom"),
        ("verify_mean_ms", ORANGE, "D", "verify", 1, (0, -7), "center", "top"),
        ("ring_prepare_ms", AQUA, "^", "ring preparation", 2, (8, -4), "left", "top"),
    ]
    for key, c, m, text, at, (dx, dy), ha, va in series:
        ys = [r[key] for r in t]
        b.plot(xt, ys, color=c, marker=m, ms=4.2 if m != "D" else 3.8, mec="white", mew=0.6, zorder=4)
        b.annotate(text, xy=(xt[at], ys[at]), xytext=(dx, dy), textcoords="offset points", ha=ha, va=va, fontsize=LABEL_PT, color=INK)
    _save(fig, "fig_lrs_scaling.pdf", stamp)
    plt.close(fig)


def fig_dudect(plt, d: dict, stamp: str) -> None:
    rows = d["rows"]
    n = len(rows)
    ys = list(range(n, 0, -1))
    fig, ax = plt.subplots(figsize=(TEXT_WIDTH_IN, 4.75))
    thr = d["threshold_abs_t"]
    ax.set_xlim(0, 5.0)
    ax.set_ylim(0.3, n + 0.9)
    ax.set_yticks(ys)
    ax.set_yticklabels([r["label"] for r in rows])
    ax.tick_params(axis="y", length=0)
    ax.grid(True, axis="x")
    ax.grid(False, axis="y")
    ax.set_xlabel(r"Welch $|t|$ (cropped), 5{,}000 timed executions per target")
    # the two runs of a target are drawn on slightly different heights so that near-equal values stay distinguishable
    up, down = 0.14, -0.14
    two_run_x, two_run_y = [], []
    for y, r in zip(ys, rows, strict=True):
        if r["second_run_abs_t"] is not None:
            ax.plot([r["recorded_abs_t"], r["second_run_abs_t"]], [y + up, y + down], color=BLUE, lw=0.6, alpha=0.5, zorder=2)
            two_run_x.append(r["second_run_abs_t"])
            two_run_y.append(y + down)
    ax.plot(
        two_run_x,
        two_run_y,
        ls="none",
        marker="o",
        ms=4.2,
        mfc="white",
        mec=BLUE,
        mew=1.0,
        label="second run (P5.1/P6.1)",
        zorder=3,
    )
    ax.plot(
        [r["recorded_abs_t"] for r in rows],
        [y + up if r["second_run_abs_t"] is not None else y for y, r in zip(ys, rows, strict=True)],
        ls="none",
        marker="o",
        ms=4.4,
        mfc=BLUE,
        mec="white",
        mew=0.7,
        label="recorded run",
        zorder=4,
    )
    ax.axvline(thr, color=CRIT, lw=0.9, ls=(0, (4, 2)), zorder=1)
    ax.annotate(
        f"threshold $|t| = {thr}$",
        xy=(thr, n + 0.9),
        xytext=(-3, -2),
        textcoords="offset points",
        ha="right",
        va="top",
        fontsize=LABEL_PT,
        color=INK,
    )
    handles, labels = ax.get_legend_handles_labels()
    ax.legend(handles[::-1], labels[::-1], loc="lower right", bbox_to_anchor=(0.86, 0.02), handletextpad=0.2)
    _save(fig, "fig_dudect.pdf", stamp)
    plt.close(fig)


FIGURES = {
    "sig_pareto": fig_sig_pareto,
    "kem_evolution": fig_kem_evolution,
    "lrs_scaling": fig_lrs_scaling,
    "dudect": fig_dudect,
}


def _dump(data: dict) -> str:
    return json.dumps(data, indent=2, ensure_ascii=True) + "\n"


def _record_count(data: dict) -> int:
    return sum(len(rows) for fig in data.values() for rows in fig.values() if isinstance(rows, list))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--verify-only", action="store_true", help="compare ledger-derived series with figure_data.json and check the PDF stamps; write nothing")
    ap.add_argument("--no-tex", action="store_true", help="render with matplotlib's STIX fonts instead of pdfLaTeX")
    ap.add_argument("--only", choices=sorted(FIGURES), action="append", help="render only the named figure(s)")
    args = ap.parse_args()

    data = collect()
    text = _dump(data)
    digest = _data_digest(text)
    if args.verify_only:
        if not DATA_JSON.exists():
            print(f"[FAIL] {DATA_JSON.name} is missing")
            return 1
        on_disk = DATA_JSON.read_bytes().decode("utf-8")
        if on_disk != text:
            print(f"[FAIL] {DATA_JSON.name} does not match the series recomputed from results/*.json")
            return 1
        pdfs = {name: (HERE / f"fig_{name}.pdf").read_bytes() for name in FIGURES if (HERE / f"fig_{name}.pdf").exists()}
        problems = _figure_problems(pdfs, data, digest)
        for msg in problems:
            print(f"[FAIL] {msg}")
        if problems:
            return 1
        n_pairs, accepted = _exchange_self_test(pdfs, data, digest)
        if accepted:
            print(f"[FAIL] the figure check accepts exchanged files: {', '.join(accepted)}")
            return 1
        sections = "".join(p.read_text(encoding="utf-8") for p in sorted((HERE.parent / "sections").glob("*.tex")))
        misplaced = [f"fig_{name}" for name in FIGURES if len(re.findall(r"\\includegraphics\[width=\\textwidth\]\{fig_" + name + r"\}", sections)) != 1]
        if misplaced:
            print(f"[FAIL] figures not included exactly once at text width by the section files: {', '.join(misplaced)}")
            return 1
        print(
            f"[PASS] {DATA_JSON.name} matches the ledgers byte-for-byte ({len(text.encode())} LF bytes, {_record_count(data)} plotted records); "
            f"{len(FIGURES)} figure PDFs each carry their own name and series digest, {n_pairs}/{n_pairs} exchanged pairs are rejected "
            f"in memory, and each figure is included once at text width"
        )
        return 0

    with open(DATA_JSON, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    plt = _setup(use_tex=not args.no_tex)
    for name, fn in FIGURES.items():
        if args.only and name not in args.only:
            continue
        fn(plt, data[name], _stamp(name, data, digest))
        print(f"wrote fig_{name}.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())

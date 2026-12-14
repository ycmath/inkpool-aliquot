#!/usr/bin/env python3
"""Reproducible 1:1 vector figures for the standalone signature-floor manuscript.

Every plotted value is extracted directly from the repository JSON ledgers under
``results/`` and ``phase7_breakthrough/``. Figures are rendered on an LNCS text-width
canvas (122 mm = 4.803 in) so ``\\includegraphics`` requires zero rescaling.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import itertools
import json
import math
import re
import sys
import zlib
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
RESULTS = REPO / "results"
DP_JSON = REPO / "phase7_breakthrough" / "track_7d_sig_gap" / "track_7d_dp_results.json"
LAYOUT_JSON = REPO / "phase7_breakthrough" / "track_7d_sig_gap" / "track_7d_layout_results.json"
EST_JSON = REPO / "phase7_breakthrough" / "track_7e_cryptanalysis" / "track_7e_estimates.json"
R8_JSON = REPO / "phase8_breakthrough" / "track_sig_streaming" / "rust_p8_bench.json"
T8_JSON = REPO / "phase8_breakthrough" / "track_sig_theory" / "sig_p8_theory_results.json"
DATA_JSON = HERE / "sig_figure_data.json"

TEXT_WIDTH_IN = 122.0 / 25.4
LABEL_PT = 7.5

BLUE = "#1b64be"
ORANGE = "#f47230"
AQUA = "#008a6e"
RED = "#c53030"
GREY = "#7a7a7a"
INK = "#191919"
INK2 = "#4d4d4d"
GRID = "#e8e8e8"
AXIS = "#9a9a9a"


def _load(path: Path) -> dict:
    with open(path, encoding="utf-8") as fh:
        return json.load(fh)


def _entry(matrix: dict, name: str) -> dict:
    hits = [k for k in matrix if k == name or k.startswith(name + " (")]
    if len(hits) != 1:
        raise KeyError(f"{name!r}: expected 1 match, got {hits}")
    return matrix[hits[0]]


def collect() -> dict:
    """Collect every plotted dataset deterministically from verified ledgers."""
    p5 = _load(RESULTS / "phase5_comparison_matrix.json")
    p8 = _load(RESULTS / "phase8_breakthrough_matrix.json")
    b7 = _load(RESULTS / "phase7_breakthrough_benchmarks.json")
    r8 = _load(R8_JSON)
    t8 = _load(T8_JSON)
    dp = _load(DP_JSON)
    lay = _load(LAYOUT_JSON)
    est = _load(EST_JSON)

    sigm = p5["signature_comparison_matrix"]
    floors = p5["phase5_redteam_and_referee_audit_ledger"]["theorem_p5_5a1_universal_floor_verification"]
    arb_floors = t8["random_subtree_pruning_and_dp"]["arbitrary_partition_floors"]

    def s5(name: str, label: str, group: str) -> dict:
        e = _entry(sigm, name)
        return {
            "id": name,
            "label": label,
            "group": group,
            "sig_bytes": e["sizes_bytes"]["signature_bytes"],
            "sign_ms": e["rust_ct_latency_ms"]["sign_mean_ms"],
        }

    r8_sigs = r8["signature_profiles"]

    def s8(name: str, label: str, group: str) -> dict:
        e = r8_sigs[name]
        return {
            "id": name,
            "label": label,
            "group": group,
            "sig_bytes": e["sig_bytes"],
            "sign_ms": e["after_sign_ms"],
        }

    mr4v7 = b7["track_7e_mr4_v7_cat1"]
    mldsa = _entry(sigm, "ML-DSA-44")["sizes_bytes"]

    pareto_pts = [
        s5("InkPool-Rank-VOLE-Sign-128", "P3 Rank-VOLE", "earlier"),
        s5("InkPool-v4-MQ2-VOLE-Sign-128", "P4 MQ2", "earlier"),
        s5("InkPool-v4-MQ2-VOLE-Sign-128xs", "P4 MQ2-xs", "earlier"),
        s5("InkPool-v5-MR4-Turbo-128", "MR4-Turbo (25x25)", "merged"),
        s5("InkPool-v5-MQ16-Turbo-128", "MQ16-Turbo", "merged"),
        s5("InkPool-v5-MQ2-Turbo-128", "MQ2-Turbo", "merged"),
        s5("InkPool-v5-TCitH-Turbo-128", "TCitH-Turbo", "tcith"),
        s5("InkPool-v5-TCitH-Compact-128", "TCitH-Compact", "tcith"),
        s5("InkPool-v5-MQ2-FloorBreaker-128", "FloorBreaker", "tcith"),
        s8("InkPool-v7-MQ2-7x18-2110", "v7-7x18", "v8"),
        s8("InkPool-v7-MQ2-7x19-2094", "v7-7x19", "v8"),
        s8("InkPool-v7-MQ2-6x20-2088", "v7-6x20", "v8"),
        s8("InkPool-v7-MQ2-6x21-2056", "v7-6x21", "v8"),
        s8("InkPool-v8-MQ2-7x19-T98", "v8-7x19-T98", "v8new"),
        s8("InkPool-v8-MQ2-6x21-T101", "v8-6x21-T101", "v8new"),
        s8("InkPool-v8-MQ2-192var", "v8-192var", "v8new"),
        s8("InkPool-v7-MQ2-Merged67-6x19-2116", "v7-Merged67-6x19", "v7m"),
        {
            "id": "InkPool-v7-MR4-Cat1-Turbo",
            "label": "MR4-v7 (28x28)",
            "group": "v7m",
            "sig_bytes": mr4v7["params"]["sig_bytes"],
            "sign_ms": round(mr4v7["rust_audit"]["sign"]["mean_us"] / 1000.0, 2),
        },
    ]

    # Exact DP frontier (best sig_bytes per tau for L <= 2^24)
    unif = dp["uniform_rows"]
    unm_dp = sorted(
        (
            {
                "tau": r["tau"],
                "k": r["k_depths"][0],
                "leaves": r["leaves"],
                "sig": r["unmerged"]["sig_bytes_w21"],
            }
            for r in unif
            if r["unmerged"]["admissible"]
        ),
        key=lambda x: (x["leaves"], x["sig"]),
    )
    mrg_dp = sorted(
        (
            {
                "tau": r["tau"],
                "k": r["k_depths"][0],
                "leaves": r["leaves"],
                "sig": r["merged67"]["sig_bytes_w21"],
            }
            for r in unif
            if r["merged67"]["admissible"]
        ),
        key=lambda x: (x["leaves"], x["sig"]),
    )

    def pareto_envelope(series: list[dict]) -> list[dict]:
        env = []
        best = math.inf
        for pt in series:
            if pt["sig"] < best:
                best = pt["sig"]
                env.append(pt)
        return env

    sched_order = [
        ((17,) * 7, "17^7"),
        ((17,) * 8, "17^8"),
        ((18,) + (17,) * 6, "18,17^6"),
        ((18,) * 7, "18^7"),
        ((19,) * 6, "19^6"),
        ((20,) * 6, "20^6"),
        ((21,) * 6, "21^6"),
        ((10,) * 12, "10^{12}"),
    ]
    comp = {(tuple(r["k_depths"]), r["layout"]): r for r in lay["comparison_rows"]}
    layout_bars = []
    for k_tup, tag in sched_order:
        layout_bars.append(
            {
                "tag": tag,
                "interleaved": 0,
                "clustered_pair_block": comp[(k_tup, "clustered_pair_block")]["delta_vs_interleaved_bytes"],
                "hybrid_2group": comp[(k_tup, "hybrid_2group")]["delta_vs_interleaved_bytes"],
                "bitrev_of_interleaved": comp[(k_tup, "bitrev_of_interleaved")]["delta_vs_interleaved_bytes"],
                "contiguous_block": comp[(k_tup, "contiguous_block")]["delta_vs_interleaved_bytes"],
            }
        )

    rss_order = (
        ("v7-7x18", "InkPool-v7-MQ2-7x18-2110", 7 * (1 << 18)),
        ("v7-7x19", "InkPool-v7-MQ2-7x19-2094", 7 * (1 << 19)),
        ("v7-6x20", "InkPool-v7-MQ2-6x20-2088", 6 * (1 << 20)),
        ("v7-6x21", "InkPool-v7-MQ2-6x21-2056", 6 * (1 << 21)),
        ("M67-6x19", "InkPool-v7-MQ2-Merged67-6x19-2116", 6 * (1 << 19)),
        ("v8-7x19-T98", "InkPool-v8-MQ2-7x19-T98", 7 * (1 << 19)),
        ("v8-6x21-T101", "InkPool-v8-MQ2-6x21-T101", 6 * (1 << 21)),
        ("v8-192var", "InkPool-v8-MQ2-192var", 6 * (1 << 21)),
    )
    rss_rows = []
    for label, pid, leaves in rss_order:
        r = r8_sigs[pid]["external_peak_rss_os"]
        rss_rows.append(
            {
                "label": label,
                "sign_kib": r["sign_delta_kib"],
                "verify_kib": r["verify_delta_kib"],
                "unstr_sign_kib": round(69.0 * leaves / 1024.0, 1),
                "unstr_verify_kib": round(56.0 * leaves / 1024.0, 1),
            }
        )

    wq = est["obligation_1_and_2a_and_3"]["witness_quantum_and_dinur"]
    aes = wq["aes128_cat1_ref"]
    f2q = wq["f2_mq_168"]["fhk17_grover_xl"]
    f16q = wq["f16_mq_52"]["fhk_grover_xl"]
    mr25 = wq["f4_minrank_25x25_r3"]["quantum_maxdepth"]
    mr27 = mr4v7["independent_estimator"]["quantum_maxdepth"]
    depths = ["unbounded", "MAXDEPTH_2^96", "MAXDEPTH_2^64", "MAXDEPTH_2^40"]
    maxdepth_series = {
        "AES-128": [aes[d]["gate_cost_log2"] for d in depths],
        "F2-MQ (168)": [f2q[d]["omega_2.3715"]["gate_cost_log2"] for d in depths],
        "F16-MQ (52)": [f16q[d]["omega_2.3715"]["gate_cost_log2"] for d in depths],
        "F4-MinRank (25x25)": [mr25[d]["hybrid_kernel_sm_grover"]["gate_cost_log2"] for d in depths],
        "MR4-v7 (28x28)": [mr27[d]["hybrid_kernel_sm_grover"]["gate_cost_log2"] for d in depths],
    }

    return {
        "fig_sig_pareto": {
            "points": pareto_pts,
            "mldsa_sig_bytes": mldsa["signature_bytes"],
            "floor_l20_w21_bytes": floors["l20_w21_tcith_bytes"],
            "floor_l30_w21_bytes": floors["l30_w21_universal_tcith_bytes"],
            "arb_floor_l20_w21_bytes": arb_floors["L_le_2_20_w21"]["floor_B"],
            "arb_floor_l24_w21_bytes": arb_floors["L_le_2_24_w21"]["floor_B"],
            "unif_l20_min_bytes": p8["lean4_formal_verification_40_160"]["uniform_grid_optimality_L20"]["w_ge_21_TCitH_bytes"],
            "unif_l24_min_bytes": p8["lean4_formal_verification_40_160"]["uniform_grid_optimality_L24"]["w_ge_21_TCitH_bytes"],
        },
        "fig_dp_gap_layouts": {
            "unmerged_env": pareto_envelope(unm_dp),
            "merged67_env": pareto_envelope(mrg_dp),
            "floor_l20_w21": floors["l20_w21_tcith_bytes"],
            "floor_l30_w21": floors["l30_w21_universal_tcith_bytes"],
            "arb_floor_l20_w21": arb_floors["L_le_2_20_w21"]["floor_B"],
            "arb_floor_l24_w21": arb_floors["L_le_2_24_w21"]["floor_B"],
            "layout_bars": layout_bars,
        },
        "fig_streaming_rss": {
            "rss_rows": rss_rows,
            "maxdepth_series": maxdepth_series,
        },
    }


def _digest(obj: object) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _setup_plt(use_tex: bool):
    import matplotlib

    matplotlib.use("pgf" if use_tex else "pdf")
    import matplotlib.pyplot as plt

    rc = {
        "font.size": LABEL_PT,
        "axes.labelsize": LABEL_PT,
        "axes.titlesize": LABEL_PT + 0.5,
        "xtick.labelsize": LABEL_PT - 0.5,
        "ytick.labelsize": LABEL_PT - 0.5,
        "legend.fontsize": LABEL_PT - 0.8,
        "axes.edgecolor": AXIS,
        "axes.linewidth": 0.6,
        "xtick.color": INK2,
        "ytick.color": INK2,
        "text.color": INK,
        "pdf.compression": 9,
    }
    if use_tex:
        rc.update(
            {
                "text.usetex": True,
                "pgf.texsystem": "pdflatex",
                "font.family": "serif",
                "pgf.preamble": "\n".join(
                    [
                        r"\usepackage[T1]{fontenc}",
                        r"\usepackage{amsmath}",
                        r"\usepackage{newtxtext}",
                        r"\usepackage[varvw]{newtxmath}",
                        r"\pdfinfoomitdate=1 \pdftrailerid{} \pdfsuppressptexinfo=-1",
                    ]
                ),
            }
        )
    plt.rcParams.update(rc)
    return plt


def _stamp_text(name: str, data: dict, data_digest: str) -> str:
    return f"figure {name.replace('_', '-')}; series-sha256 {_digest(data[name])}; figure-data-sha256 {data_digest}"


def _stamp_meta(name: str, data: dict, data_digest: str) -> dict:
    return {
        "Title": name.replace("_", "-"),
        "Subject": _stamp_text(name, data, data_digest),
        "Creator": "make_sig_figures.py",
        "Producer": None,
        "CreationDate": None,
        "ModDate": None,
    }


def _save(fig, name: str, data: dict, data_digest: str) -> None:
    out = HERE / f"{name}.pdf"
    fig.savefig(out, format="pdf", metadata=_stamp_meta(name, data, data_digest), bbox_inches="tight", pad_inches=0.03)
    print(f"wrote {out.name}")


def render_pareto(plt, data: dict, data_digest: str) -> None:
    d = data["fig_sig_pareto"]
    fig, ax = plt.subplots(figsize=(TEXT_WIDTH_IN, 2.45))
    ax.set_xscale("log")
    ax.grid(True, which="major", color=GRID, linewidth=0.5, zorder=0)

    styles = {
        "earlier": (GREY, "o", "Phase 3--4"),
        "merged": (ORANGE, "s", "Phase 5.1 merged"),
        "tcith": (BLUE, "^", "Phase 5.1 unmerged"),
        "v8": (AQUA, "D", "Phase 8 streaming"),
        "v8new": ("#6b3fa0", "v", "Phase 8 compact/192var"),
        "v7m": (RED, "P", "Hardened/merged"),
    }
    for grp, (col, mk, lbl) in styles.items():
        pts = [p for p in d["points"] if p["group"] == grp]
        ax.scatter(
            [p["sign_ms"] for p in pts],
            [p["sig_bytes"] for p in pts],
            color=col,
            marker=mk,
            s=28,
            label=lbl,
            zorder=4,
            edgecolors="white",
            linewidths=0.4,
        )

    # Pareto frontier
    ordered = sorted(d["points"], key=lambda p: (p["sign_ms"], p["sig_bytes"]))
    front_x, front_y = [], []
    best = math.inf
    for p in ordered:
        if p["sig_bytes"] < best:
            best = p["sig_bytes"]
            front_x.append(p["sign_ms"])
            front_y.append(p["sig_bytes"])
    ax.step(front_x, front_y, where="post", color=INK2, linewidth=0.85, linestyle="-", zorder=3)

    ax.axhline(d["mldsa_sig_bytes"], color=GREY, linestyle="--", linewidth=0.75, zorder=2)
    ax.text(5.8, d["mldsa_sig_bytes"] + 16, f"ML-DSA-44 ({d['mldsa_sig_bytes']:,} B)", fontsize=6.0, color=INK2)
    ax.axhline(d["unif_l20_min_bytes"], color=AQUA, linestyle=":", linewidth=0.85, zorder=2)
    ax.text(5.8, d["unif_l20_min_bytes"] + 14, f"Lean 4 $L\\le 2^{{20}}$ unif. opt. ({d['unif_l20_min_bytes']:,} B)", fontsize=6.0, color=AQUA)
    ax.axhline(d["arb_floor_l20_w21_bytes"], color="#6b3fa0", linestyle="-.", linewidth=0.8, zorder=2)
    ax.text(1.1e6, d["arb_floor_l20_w21_bytes"] + 10, f"Arb. $L\\le 2^{{20}}$ ({d['arb_floor_l20_w21_bytes']:,}) / $L\\le 2^{{24}}$ opt. ({d['unif_l24_min_bytes']:,} B)", fontsize=5.6, color="#6b3fa0", ha="right", va="bottom", bbox={"boxstyle": "square,pad=0.08", "fc": "white", "ec": "none", "alpha": 0.85})
    ax.axhline(d["floor_l20_w21_bytes"], color=BLUE, linestyle="--", linewidth=0.75, zorder=2)
    ax.text(5.8, d["floor_l20_w21_bytes"] - 14, f"Heap $L\\le 2^{{20}}$ ({d['floor_l20_w21_bytes']:,}) / arb. $L\\le 2^{{24}}$ ({d['arb_floor_l24_w21_bytes']:,} B)", fontsize=5.8, color=BLUE, va="top")
    ax.axhline(d["floor_l30_w21_bytes"], color=INK2, linestyle=":", linewidth=0.8, zorder=2)
    ax.text(5.8, d["floor_l30_w21_bytes"] - 14, f"Heap $L\\le 2^{{30}}$ floor ({d['floor_l30_w21_bytes']:,} B)", fontsize=6.0, color=INK2, va="top")

    offsets = {
        "P3 Rank-VOLE": ((6, 0), "offset points", "left"),
        "P4 MQ2": ((-6, -6), "offset points", "right"),
        "P4 MQ2-xs": ((-7, -4), "offset points", "right"),
        "MR4-Turbo (25x25)": ((-2, 15), "offset points", "left"),
        "MQ16-Turbo": ((-5, 5), "offset points", "right"),
        "MQ2-Turbo": ((-5, -6), "offset points", "right"),
        "TCitH-Turbo": ((6, 5), "offset points", "left"),
        "TCitH-Compact": ((3600, 2335), "data", "left"),
        "FloorBreaker": ((7500, 2495), "data", "left"),
        "v7-7x18": ((3452, 2495), "data", "right"),
        "v7-7x19": ((5423, 1945), "data", "right"),
        "v7-6x20": ((35000, 1945), "data", "left"),
        "v7-6x21": ((35000, 1815), "data", "left"),
        "v8-7x19-T98": ((100000, 2495), "data", "left"),
        "v8-6x21-T101": ((18000, 1815), "data", "right"),
        "v8-192var": ((100000, 2245), "data", "left"),
        "v7-Merged67-6x19": ((6301, 2605), "data", "left"),
        "MR4-v7 (28x28)": ((7, 0), "offset points", "left"),
    }
    for p in d["points"]:
        xytext, coord_mode, ha = offsets[p["label"]]
        use_arrow = coord_mode == "data" or abs(xytext[0]) > 9 or abs(xytext[1]) > 10
        ax.annotate(
            p["label"],
            (p["sign_ms"], p["sig_bytes"]),
            xytext=xytext,
            textcoords=coord_mode,
            fontsize=5.8,
            ha=ha,
            va="center",
            color=INK,
            arrowprops={"arrowstyle": "-", "color": AXIS, "lw": 0.45} if use_arrow else None,
        )

    ax.set_xlim(4.8, 1200000)
    ax.set_ylim(1740, 3260)
    ax.set_xlabel("Mean Rust signing time (ms, log scale)")
    ax.set_ylabel("Signature size (bytes)")
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor=GRID, ncol=2, fontsize=6.0)
    fig.tight_layout()
    _save(fig, "fig_sig_pareto", data, data_digest)
    plt.close(fig)


def render_dp_layouts(plt, data: dict, data_digest: str) -> None:
    d = data["fig_dp_gap_layouts"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(TEXT_WIDTH_IN, 2.45), gridspec_kw={"width_ratios": [1.05, 1.0]})

    # Panel (a): DP optima vs L
    u_env = d["unmerged_env"]
    m_env = d["merged67_env"]
    ax1.set_xscale("log")
    ax1.step([p["leaves"] for p in u_env], [p["sig"] for p in u_env], where="post", color=BLUE, linewidth=1.2, label="Unmerged ($c=49$)")
    ax1.scatter([p["leaves"] for p in u_env], [p["sig"] for p in u_env], color=BLUE, s=16, zorder=4)
    ax1.step([p["leaves"] for p in m_env], [p["sig"] for p in m_env], where="post", color=ORANGE, linewidth=1.1, linestyle="--", label="Merged67 ($c=67$)")
    ax1.scatter([p["leaves"] for p in m_env], [p["sig"] for p in m_env], color=ORANGE, s=14, marker="s", zorder=4)

    for cap, lbl in ((1 << 20, "$2^{20}$"), (1 << 22, "$2^{22}$"), (1 << 24, "$2^{24}$")):
        ax1.axvline(cap, color=AXIS, linestyle=":", linewidth=0.7)
        ax1.text(cap * 0.92, 2670, lbl, ha="right", fontsize=6.3, color=INK2)
    ax1.axhline(d["arb_floor_l20_w21"], color="#6b3fa0", linestyle="-.", linewidth=0.8)
    ax1.text(6e3, d["arb_floor_l20_w21"] + 14, f"Arb. $L\\le 2^{{20}}$ ({d['arb_floor_l20_w21']:,})", fontsize=6.0, color="#6b3fa0")
    ax1.axhline(d["floor_l20_w21"], color=AQUA, linestyle=":", linewidth=0.8)
    ax1.text(6e3, d["floor_l20_w21"] + 12, f"Heap $L\\le 2^{{20}}$ ({d['floor_l20_w21']:,})", fontsize=6.0, color=AQUA)
    ax1.axhline(d["floor_l30_w21"], color=INK2, linestyle=":", linewidth=0.8)
    ax1.text(6e3, d["floor_l30_w21"] + 12, f"Heap $L\\le 2^{{30}}$ ({d['floor_l30_w21']:,})", fontsize=6.0, color=INK2)

    ax1.set_xlim(4e3, 2.2e7)
    ax1.set_ylim(1840, 2740)
    ax1.grid(True, color=GRID, linewidth=0.45)
    ax1.set_xlabel("Total leaves $L$ (log scale)")
    ax1.set_ylabel("Minimal signature size (B)")
    ax1.set_title("(a) Exact DP Pareto frontier ($w=21$ B)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor=GRID)

    # Panel (b): Layout penalties
    bars = d["layout_bars"]
    y = list(range(len(bars)))
    series = [
        ("clustered_pair_block", "Clustered pair", AQUA, "^"),
        ("hybrid_2group", "2-group hybrid", ORANGE, "s"),
        ("bitrev_of_interleaved", "Bitrev(interleaved)", RED, "D"),
        ("contiguous_block", "Contiguous block", BLUE, "o"),
    ]
    for key, lbl, col, mk in series:
        vals = [row[key] for row in bars]
        ax2.scatter(vals, y, color=col, marker=mk, s=22, label=lbl, zorder=4)
    ax2.axvline(0, color=INK2, linewidth=0.8)
    for row_i, row in enumerate(bars):
        ax2.hlines(row_i, 0, row["contiguous_block"], color=GRID, linewidth=1.2, zorder=1)
    ax2.set_yticks(y)
    ax2.set_yticklabels([f"${row['tag']}$" for row in bars], fontsize=6.5)
    ax2.invert_yaxis()
    ax2.set_xlim(-30, 700)
    ax2.grid(True, axis="x", color=GRID, linewidth=0.45)
    ax2.set_xlabel("Size penalty vs.\\ interleaved (B)")
    ax2.set_title("(b) Leaf-assignment penalties")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor=GRID, fontsize=6.2)

    fig.tight_layout()
    _save(fig, "fig_dp_gap_layouts", data, data_digest)
    plt.close(fig)


def render_streaming_rss(plt, data: dict, data_digest: str) -> None:
    d = data["fig_streaming_rss"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(TEXT_WIDTH_IN, 2.28), gridspec_kw={"width_ratios": [1.0, 1.05]})

    # Panel (a): Peak RSS (KiB, log scale)
    rows = d["rss_rows"]
    y = list(range(len(rows)))
    h = 0.28
    ax1.barh([i - h / 2 for i in y], [r["sign_kib"] for r in rows], height=h, color=BLUE, label="Streamed Sign OS RSS")
    ax1.barh([i + h / 2 for i in y], [r["unstr_sign_kib"] for r in rows], height=h, color=ORANGE, alpha=0.85, label="Unstreamed Sign ($69L$)")
    ax1.set_xscale("log")
    ax1.axvline(200, color=RED, linestyle="--", linewidth=0.8)
    ax1.text(235, -0.45, "< 200 KiB limit", fontsize=6.0, color=RED, va="center")
    ax1.set_yticks(y)
    ax1.set_yticklabels([r["label"] for r in rows], fontsize=6.2)
    ax1.set_ylim(len(rows) - 0.35, -0.95)
    ax1.set_xlim(20, 2.5e6)
    ax1.grid(True, axis="x", color=GRID, linewidth=0.45)
    ax1.set_xlabel("Peak memory (KiB, log scale)")
    ax1.set_title("(a) Phase 8 streaming vs.\\ $69L$ RAM")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor=GRID, fontsize=6.0)

    # Panel (b): MAXDEPTH
    xs = [0, 1, 2, 3]
    x_lbls = ["Unb.", "$2^{96}$", "$2^{64}$", "$2^{40}$"]
    m_styles = [
        ("AES-128", INK, "--", None),
        ("F2-MQ (168)", BLUE, "-", "^"),
        ("F16-MQ (52)", AQUA, "-", "s"),
        ("F4-MinRank (25x25)", RED, ":", "o"),
        ("MR4-v7 (28x28)", ORANGE, "-", "D"),
    ]
    ms = d["maxdepth_series"]
    for name, col, ls, mk in m_styles:
        ax2.plot(xs, ms[name], color=col, linestyle=ls, marker=mk, markersize=4.0, linewidth=1.1, label=name)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(x_lbls)
    ax2.set_ylim(72, 140)
    ax2.grid(True, color=GRID, linewidth=0.45)
    ax2.set_xlabel("NIST \\textsf{MAXDEPTH} bound")
    ax2.set_ylabel("Quantum cost ($\\log_2$ gates)")
    ax2.set_title("(b) Witness \\textsf{MAXDEPTH} cost")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, edgecolor=GRID, fontsize=5.8)

    fig.tight_layout()
    _save(fig, "fig_streaming_rss", data, data_digest)
    plt.close(fig)


_PDF_ESCAPES = {b"n": b"\n", b"r": b"\r", b"t": b"\t", b"b": b"\b", b"f": b"\f", b"(": b"(", b")": b")", b"\\": b"\\"}


def _pdf_text(blob: bytes) -> str:
    return blob[2:].decode("utf-16-be") if blob.startswith(b"\xfe\xff") else blob.decode("latin-1")


def _pdf_literal(body: bytes) -> str:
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


def _pdf_subjects(raw: bytes) -> set[str]:
    blobs = [raw]
    for m in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", raw, re.S):
        with contextlib.suppress(zlib.error):
            blobs.append(zlib.decompress(m.group(1)))
    found = {_pdf_literal(m.group(1)) for blob in blobs for m in re.finditer(rb"/Subject\s*\(((?:\\.|[^\\)])*)\)", blob, re.S)}
    found |= {_pdf_text(bytes.fromhex(m.group(1).decode())) for blob in blobs for m in re.finditer(rb"/Subject\s*<([0-9A-Fa-f\s]*)>", blob)}
    return found


def verify_only() -> int:
    data = collect()
    frozen_txt = DATA_JSON.read_text(encoding="utf-8")
    want_txt = json.dumps(data, indent=2) + "\n"
    if frozen_txt != want_txt:
        print(f"[FAIL] {DATA_JSON.name} differs from ledger extraction")
        return 1
    data_digest = hashlib.sha256(frozen_txt.encode("utf-8")).hexdigest()
    names = ("fig_sig_pareto", "fig_dp_gap_layouts", "fig_streaming_rss")
    raws = {}
    for name in names:
        pdf = HERE / f"{name}.pdf"
        if not pdf.exists():
            print(f"[FAIL] missing {pdf.name}")
            return 1
        raw = pdf.read_bytes()
        raws[name] = raw
        want_subj = _stamp_text(name, data, data_digest)
        got_subjs = _pdf_subjects(raw)
        if got_subjs != {want_subj}:
            print(f"[FAIL] {pdf.name} subject mismatch: got {got_subjs}, want {want_subj!r}")
            return 1
    for a, b in itertools.combinations(names, 2):
        if _pdf_subjects(raws[b]) == {_stamp_text(a, data, data_digest)}:
            print(f"[FAIL] self-test swap check failed for {a}, {b}")
            return 1
    print(f"[PASS] sig_figure_data.json and 3 figure PDFs verified ({len(frozen_txt)} LF bytes, digest {data_digest[:12]}...)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--verify-only", action="store_true")
    ap.add_argument("--no-tex", action="store_true")
    args = ap.parse_args()
    if args.verify_only:
        return verify_only()

    data = collect()
    txt = json.dumps(data, indent=2) + "\n"
    DATA_JSON.write_text(txt, encoding="utf-8", newline="\n")
    data_digest = hashlib.sha256(txt.encode("utf-8")).hexdigest()

    plt = _setup_plt(use_tex=not args.no_tex)
    render_pareto(plt, data, data_digest)
    render_dp_layouts(plt, data, data_digest)
    render_streaming_rss(plt, data, data_digest)
    return verify_only()


if __name__ == "__main__":
    sys.exit(main())

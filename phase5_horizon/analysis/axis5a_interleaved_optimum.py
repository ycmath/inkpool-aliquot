#!/usr/bin/env python3
"""Exact minimum cover caps for the interleaved complete-heap layout of the unmerged signature engine.

Theorem P5-5A.1 bounds the signature size of *every* assignment of leaves to
repetitions by counting all tau-subsets of leaves with a small cover.  The Rust
engines use one specific assignment: with depths ``K_0, ..., K_{tau-1}`` taking at
most two distinct values ``K_lo <= K_hi``, leaf ``d`` of repetition ``e`` is stored at

    position(e, d) = d * tau + e                                   if d < 2^K_lo,
    position(e, d) = 2^K_lo * tau + (d - 2^K_lo) * n_hi + rank(e)  otherwise,

where ``n_hi`` is the number of repetitions of depth ``K_hi`` and ``rank(e)`` is the
rank of ``e`` among them (``V5Params::leaf_pos`` in ``axis5a_sign.rs``).  Position
``p`` is leaf ``L + p`` of the complete binary heap with ``L = sum_e 2^K_e`` leaves.

For each depth vector in ``SCHEDULES`` this script computes the exact distribution
of the cover size over the true challenge space ``prod_e [0, 2^K_e)``, including the
all-zero tuple, which the unmerged engine admits.  With ``A_T`` the number of
challenge tuples whose cover has at most ``T`` nodes, ``b = sum_e K_e`` and
``g = max(0, 128 + tau - b)``, a cap ``T`` is admitted when

    2^25 * A_T >= 2^(b + g),

that is, when the expected number ``2^(b + g) / A_T`` of hash evaluations of the
challenge search is at most ``2^25``.  The test is evaluated in exact integer
arithmetic; logarithms are computed for presentation only.  The ledger records
``A_T`` at the minimal admitted cap and at the cap below it, which certifies
minimality because ``A_T`` is non-decreasing in ``T``.

The count is computed by a generating function over the heap.  For a subtree and a
set ``S`` of repetitions, the coefficient of ``z^j`` counts the ways to select one
leaf of each repetition in ``S`` inside the subtree so that the cover of the
selection inside the subtree has ``j`` nodes.  A subtree without a selected leaf
contributes ``z`` (its root is one cover node), a selected leaf contributes ``1``,
and an internal node multiplies the polynomials of its children, summed over the
splits of ``S``.  Identical subtrees are computed once.  The routine is checked
against direct enumeration on small uniform and mixed-depth vectors on every run
and, for uniform vectors, against the independently written dynamic programs of
``phase6_frontier/h3_1_blind_2pc/blind_2pc_proto.py``.

    python axis5a_interleaved_optimum.py                # recompute and write the ledger
    python axis5a_interleaved_optimum.py --verify-only  # recompute and compare, write nothing

Only the two rows that name an implemented profile exist as signing code.  The
other rows are parameter sets without implementation, test vectors or timings, and
the list of depth vectors is a finite sample: no optimality is claimed outside it.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LEDGER = REPO / "results" / "phase5_axis5a_interleaved_optimum.json"

WITNESS_BYTES = 21  # F_2-MQ, n = m = 168
PER_REP_BYTES = 49  # 17-byte QuickSilver coefficient + 32-byte hidden-leaf commitment
FIXED_BYTES = 52  # 16-byte salt + 4-byte counter + 32-byte challenge hash
SEED_BYTES = 16
SOUNDNESS_BITS = 128
GRIND_BUDGET_LOG2 = 25
T_CAP = 120  # cover sizes above this value are not counted; every recorded cap is smaller

# (depth vector, name of the implemented profile or None, cover cap of that profile or None)
SCHEDULES: tuple[tuple[tuple[int, ...], str | None, int | None], ...] = (
    ((19,) * 6, "InkPool-v5-MQ2-FloorBreaker-128", 103),
    ((20,) * 6, None, None),
    ((16,) * 7, None, None),
    ((17,) * 7, "InkPool-v5-TCitH-Compact-128", 106),
    ((18,) * 7, None, None),
    ((19,) * 7, None, None),
    ((15,) * 8, None, None),
    ((16,) * 8, None, None),
    ((17,) * 8, None, None),
    ((18,) * 8, None, None),
    ((18,) + (17,) * 6, None, None),
)

# small depth vectors on which the generating function is compared with direct enumeration
SELF_TEST_VECTORS: tuple[tuple[int, ...], ...] = ((2, 2, 2), (3, 3), (3, 2, 2), (2, 2, 2, 2), (4, 3, 3), (3, 3, 2, 2, 2))


# ------------------------------------------------------------------------------------------- layout
def leaf_labels(k_depths: tuple[int, ...]) -> np.ndarray:
    """Repetition index of every leaf position, following ``V5Params::leaf_pos``."""
    if len(set(k_depths)) > 2:
        raise ValueError("the layout is defined for at most two distinct depths")
    tau = len(k_depths)
    k_lo, k_hi = min(k_depths), max(k_depths)
    n_lo = 1 << k_lo
    head = np.arange(n_lo * tau, dtype=np.int64) % tau
    if k_lo == k_hi:
        return head
    deep = np.array([e for e, k in enumerate(k_depths) if k == k_hi], dtype=np.int64)
    tail = deep[np.arange(((1 << k_hi) - n_lo) * len(deep), dtype=np.int64) % len(deep)]
    return np.concatenate([head, tail])


def heap_shapes(labels: np.ndarray) -> tuple[int, list[tuple[int, int] | None]]:
    """Distinct subtree shapes of the complete heap whose leaf ``L + p`` has label ``labels[p]``.

    Shape ``i < tau`` is a leaf of repetition ``i``; every other shape is an unordered
    pair of earlier shapes.  Returns the shape of the root and the list of shapes.
    """
    n = len(labels)
    tau = int(labels.max()) + 1
    shapes: list[tuple[int, int] | None] = [None] * tau
    if n == 1:
        return int(labels[0]), shapes
    sig = np.empty(2 * n, dtype=np.int64)
    sig[n:] = labels
    index: dict[tuple[int, int], int] = {}
    for level in range((n - 1).bit_length() - 1, -1, -1):
        ks = np.arange(1 << level, min(1 << (level + 1), n), dtype=np.int64)
        left, right = sig[2 * ks], sig[2 * ks + 1]
        keys, inverse = np.unique((np.minimum(left, right) << 32) | np.maximum(left, right), return_inverse=True)
        ids = np.empty(len(keys), dtype=np.int64)
        for j, key in enumerate(keys.tolist()):
            pair = (key >> 32, key & 0xFFFFFFFF)
            if pair not in index:
                index[pair] = len(shapes)
                shapes.append(pair)
            ids[j] = index[pair]
        sig[ks] = ids[inverse]
    return int(sig[1]), shapes


# ------------------------------------------------------------------------------ generating function
# A truncated polynomial is a pair (lo, value): coefficient j occupies bits [(j - lo) * width, (j - lo + 1) * width)
# of ``value``.  Every coefficient counts challenge tuples and is therefore smaller than 2^b < 2^width.
def _accumulate(table: dict[int, tuple[int, int]], mask: int, poly: tuple[int, int], width: int) -> None:
    held = table.get(mask)
    if held is None:
        table[mask] = poly
        return
    (lo_a, val_a), (lo_b, val_b) = (held, poly) if held[0] <= poly[0] else (poly, held)
    table[mask] = (lo_a, val_a + (val_b << ((lo_b - lo_a) * width)))


def cover_distribution(k_depths: tuple[int, ...], t_cap: int = T_CAP) -> list[int]:
    """``out[j]`` = number of challenge tuples whose cover has exactly ``j`` nodes, for ``j <= t_cap``."""
    tau = len(k_depths)
    width = sum(k_depths) + 2
    root, shapes = heap_shapes(leaf_labels(k_depths))
    full = (1 << tau) - 1
    tables: list[dict[int, tuple[int, int]]] = []
    for i, shape in enumerate(shapes):
        if shape is None:
            tables.append({1 << i: (0, 1)})
            continue
        left, right = tables[shape[0]], tables[shape[1]]
        out: dict[int, tuple[int, int]] = {}
        # one child holds no selected leaf: its root is a cover node
        for side in (left, right):
            for mask, (lo, val) in side.items():
                if lo + 1 <= t_cap and (i != root or mask == full):
                    _accumulate(out, mask, (lo + 1, val), width)
        # both children hold selected leaves of disjoint repetition sets
        right_items = list(right.items())
        for m_left, (lo_l, val_l) in left.items():
            for m_right, (lo_r, val_r) in right_items:
                if m_left & m_right or (i == root and m_left | m_right != full):
                    continue
                lo = lo_l + lo_r
                if lo > t_cap:
                    continue
                val = (val_l * val_r) & ((1 << ((t_cap - lo + 1) * width)) - 1)
                _accumulate(out, m_left | m_right, (lo, val), width)
        tables.append(out)
    lo, val = tables[root].get(full, (0, 0))
    slot = (1 << width) - 1
    return [0] * lo + [(val >> (j * width)) & slot for j in range(t_cap - lo + 1)]


def _cover_size(n_leaves: int, hidden: tuple[int, ...]) -> int:
    marked: set[int] = set()
    for pos in hidden:
        node = n_leaves + pos
        while node >= 1 and node not in marked:
            marked.add(node)
            node >>= 1
    return sum(1 for node in marked if node < n_leaves for child in (2 * node, 2 * node + 1) if child not in marked)


def enumerated_distribution(k_depths: tuple[int, ...]) -> list[int]:
    """The same distribution by direct enumeration of all challenge tuples (small vectors only)."""
    labels = leaf_labels(k_depths).tolist()
    owned = [[p for p, lab in enumerate(labels) if lab == e] for e in range(len(k_depths))]
    assert [len(o) for o in owned] == [1 << k for k in k_depths]
    out = [0] * (len(k_depths) * max(k_depths) + 2)
    for hidden in itertools.product(*owned):
        out[_cover_size(len(labels), hidden)] += 1
    return out


def subset_cover_cumulative(depth: int, tau: int, t_cap: int) -> list[int]:
    """``out[T]`` = number of tau-subsets of the leaves of the perfect tree with 2^depth leaves whose cover
    has at most ``T`` nodes.  This is the quantity M_{L,tau}(T) of the counting condition for L = 2^depth."""
    width = tau * depth + 8
    keep = (1 << ((t_cap + 1) * width)) - 1
    z = 1 << width
    # polys[s] encodes the cover-size distribution of s-subsets of the current subtree
    polys = [z, 1] + [0] * (tau - 1)
    for _ in range(depth):
        child = polys
        polys = [z] + [sum(child[a] * child[s - a] for a in range(s + 1)) & keep for s in range(1, tau + 1)]
    slot = (1 << width) - 1
    return list(itertools.accumulate((polys[tau] >> (j * width)) & slot for j in range(t_cap + 1)))


def counting_relaxation_check() -> dict:
    """The floor of 1,988 bytes for L <= 2^20 and a 21-byte witness is attained by the unrestricted subset count."""
    depth, tau, t_open = 20, 8, 86
    counts = subset_cover_cumulative(depth, tau, t_open)
    threshold = 1 << (tau + 103)
    return {
        "leaves": 1 << depth,
        "tau": tau,
        "t_open": t_open,
        "threshold": f"2^{tau + 103}",
        "subsets_with_cover_le_t_open": str(counts[t_open]),
        "meets_threshold_at_t_open": counts[t_open] >= threshold,
        "meets_threshold_at_t_open_minus_1": counts[t_open - 1] >= threshold,
        "signature_bytes": signature_bytes(tau, t_open),
    }


def self_test() -> int:
    """Compare the generating function with direct enumeration; returns the number of vectors checked."""
    for vec in SELF_TEST_VECTORS:
        brute = enumerated_distribution(vec)
        fast = cover_distribution(vec, t_cap=len(brute) - 1)
        assert fast == brute, f"generating function disagrees with enumeration on {vec}"
        assert sum(fast) == 1 << sum(vec), f"distribution of {vec} does not sum to the challenge-space size"
    # the unrestricted subset count of the counting condition, on a perfect tree with 16 leaves
    depth, tau = 4, 3
    brute = [0] * (tau * depth + 2)
    for subset in itertools.combinations(range(1 << depth), tau):
        brute[_cover_size(1 << depth, subset)] += 1
    assert subset_cover_cumulative(depth, tau, len(brute) - 1) == list(itertools.accumulate(brute))
    return len(SELF_TEST_VECTORS)


# ------------------------------------------------------------------------------------- study
def grind_bits(k_depths: tuple[int, ...]) -> int:
    return max(0, SOUNDNESS_BITS + len(k_depths) - sum(k_depths))


def budget_met(k_depths: tuple[int, ...], admitted: int) -> bool:
    """Exact form of ``2^g / p_open <= 2^25`` with ``p_open = admitted / 2^b``."""
    return (admitted << GRIND_BUDGET_LOG2) >= 1 << (sum(k_depths) + grind_bits(k_depths))


def expected_trials(k_depths: tuple[int, ...], admitted: int) -> Fraction:
    return Fraction(1 << (sum(k_depths) + grind_bits(k_depths)), admitted)


def signature_bytes(tau: int, t_open: int) -> int:
    return FIXED_BYTES + tau * (WITNESS_BYTES + PER_REP_BYTES) + SEED_BYTES * t_open


def _trials_fields(k_depths: tuple[int, ...], admitted: int, suffix: str) -> dict:
    if admitted == 0:
        return {f"expected_trials{suffix}": None, f"log2_expected_trials{suffix}": None}
    trials = expected_trials(k_depths, admitted)
    return {
        f"expected_trials{suffix}": float(round(trials, 2)),
        f"log2_expected_trials{suffix}": round(math.log2(trials), 6),
    }


def _reference_count(bp, tau: int, k_depth: int, t_open: int) -> int:
    """Count of the independently written dynamic programs of blind_2pc_proto (uniform depths only)."""
    if tau & (tau - 1) == 0:
        good, _, total, _ = bp._exact_rep_dp_pow2_tau(tau, k_depth, t_open)
    else:
        good, _, total, _ = bp._exact_rep_dp_subtree_general(tau, k_depth, t_open)
    assert total == 1 << (tau * k_depth)
    return good


def row(bp, k_depths: tuple[int, ...], name: str | None, implemented_t: int | None) -> dict:
    tau, bits, grind = len(k_depths), sum(k_depths), grind_bits(k_depths)
    cumulative = list(itertools.accumulate(cover_distribution(k_depths)))
    t_min = next((t for t, count in enumerate(cumulative) if budget_met(k_depths, count)), None)
    if t_min is None or t_min == 0:
        raise ValueError(f"no admitted cap in (0, {T_CAP}] for depths {k_depths}")
    at, below = cumulative[t_min], cumulative[t_min - 1]
    assert budget_met(k_depths, at) and not budget_met(k_depths, below)
    uniform = len(set(k_depths)) == 1
    if uniform:
        assert _reference_count(bp, tau, k_depths[0], t_min) == at, "disagreement with blind_2pc_proto at the minimal cap"
        assert _reference_count(bp, tau, k_depths[0], t_min - 1) == below, "disagreement with blind_2pc_proto below the minimal cap"
    out = {
        "k_depths": list(k_depths),
        "tau": tau,
        "leaves": sum(1 << k for k in k_depths),
        "challenge_bits": bits,
        "w_grind": grind,
        "second_stage_bits": bits - tau + grind,
        "min_t_open": t_min,
        "admitted_tuples_at_min_t_open": str(at),
        "admitted_tuples_at_min_t_open_minus_1": str(below),
        "budget_met_at_min_t_open": True,
        "budget_met_at_min_t_open_minus_1": False,
        **_trials_fields(k_depths, at, "_at_min_t_open"),
        **_trials_fields(k_depths, below, "_at_min_t_open_minus_1"),
        "signature_bytes_at_min_t_open": signature_bytes(tau, t_min),
        "cross_checked_against_blind_2pc_proto": uniform,
        "implemented_profile": name,
    }
    if name is not None and implemented_t is not None:
        count = cumulative[implemented_t]
        assert budget_met(k_depths, count), "the implemented cap does not meet the budget"
        out["implemented_t_open"] = implemented_t
        out["implemented_admitted_tuples"] = str(count)
        out["implemented_p_open"] = round(count / (1 << bits), 6)
        out.update(_trials_fields(k_depths, count, "_implemented"))
        out["implemented_signature_bytes"] = signature_bytes(tau, implemented_t)
    return out


def compute() -> dict:
    checked = self_test()
    print(f"  self-test: generating function equals direct enumeration on {checked} small depth vectors", flush=True)
    sys.path.insert(0, str(REPO / "phase6_frontier" / "h3_1_blind_2pc"))
    import blind_2pc_proto as bp  # heavy module, imported on demand

    rows = []
    for k_depths, name, implemented_t in SCHEDULES:
        t0 = time.time()
        rows.append(row(bp, k_depths, name, implemented_t))
        r = rows[-1]
        print(f"  K={k_depths}: T_open={r['min_t_open']}  W={r['expected_trials_at_min_t_open']:.2f}  {r['signature_bytes_at_min_t_open']} B  [{time.time() - t0:.0f}s]", flush=True)
    capped = [r for r in rows if r["leaves"] <= 1 << 20]
    least = min(r["signature_bytes_at_min_t_open"] for r in capped)
    best = min(rows, key=lambda r: (r["signature_bytes_at_min_t_open"], r["leaves"]))
    return {
        "schema_version": "5.1.0-interleaved-optimum-2",
        "description": "Exact minimal cover caps of the interleaved complete-heap unmerged engine under a 2^25 search budget (parameter study; only the rows that name an implemented profile exist as code)",
        "cost_model": {
            "witness_bytes": WITNESS_BYTES,
            "per_repetition_bytes": PER_REP_BYTES,
            "fixed_bytes": FIXED_BYTES,
            "seed_bytes": SEED_BYTES,
            "soundness_bits": SOUNDNESS_BITS,
            "grind_budget_log2": GRIND_BUDGET_LOG2,
            "r_bad_log2": "tau",
            "layout": "V5Params::leaf_pos: interleaved through the smaller depth, remaining leaves interleaved among the deeper repetitions",
        },
        "admission_rule": "2^25 * A_T >= 2^(b + g) in exact integers, with A_T the admitted challenge tuples (all-zero tuple included), b = sum of depths, g = max(0, 128 + tau - b)",
        "domain": "the depth vectors listed in rows (ten uniform, one with two depths); no optimality is claimed outside this list",
        "method": {
            "count": "generating function over distinct heap subtree shapes and repetition subsets, exact integers",
            "self_test_vectors": [list(v) for v in SELF_TEST_VECTORS],
            "cross_check": "blind_2pc_proto._exact_rep_dp_pow2_tau / _exact_rep_dp_subtree_general at min_t_open and min_t_open - 1 for uniform depth vectors",
            "minimality": "A_T is recorded at min_t_open and at min_t_open - 1; the budget test passes at the first and fails at the second",
            "t_cap": T_CAP,
        },
        "rows": rows,
        "smallest_signature_in_rows": {
            "k_depths": best["k_depths"],
            "leaves": best["leaves"],
            "min_t_open": best["min_t_open"],
            "signature_bytes": best["signature_bytes_at_min_t_open"],
        },
        "smallest_signature_with_leaves_le_2pow20": {
            "signature_bytes": least,
            "attained_by": [r["k_depths"] for r in capped if r["signature_bytes_at_min_t_open"] == least],
        },
        "counting_relaxation_check": counting_relaxation_check(),
    }


def _dump(data: dict) -> str:
    return json.dumps(data, indent=2, ensure_ascii=True) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--verify-only", action="store_true", help="recompute every count and compare with the ledger; write nothing")
    args = ap.parse_args()
    text = _dump(compute())
    if args.verify_only:
        if not LEDGER.exists():
            print(f"[FAIL] {LEDGER.name} is missing")
            return 1
        if text != LEDGER.read_bytes().decode("utf-8"):
            print(f"[FAIL] {LEDGER.name} does not match the recomputed values")
            return 1
        print(f"[PASS] {LEDGER.name} verified byte-for-byte ({len(text.encode())} LF bytes, {len(SCHEDULES)} depth vectors, exact integer counts and budget tests)")
        return 0
    with open(LEDGER, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    print(f"wrote {LEDGER.relative_to(REPO).as_posix()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

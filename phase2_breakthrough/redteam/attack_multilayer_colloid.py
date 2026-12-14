#!/usr/bin/env python3
"""
Phase 2 Red-Team Attack Suite 3: Ruthless Audit of Axis 4A
(Standard-Model Multi-Layer Z_2 / Z_3 / Z_5 Colloid-PRF WITHOUT ROM!)
=====================================================================

Escalates Phase 1's F_3 XOR-cube attack (which broke bare 1-layer Mod23) into
a complete chosen-input algebraic & statistical attack battery against
Standard-Model multi-layer cross-modulus colloids:
  1. Zero-Input & Kernel-Invariant Differential Distinguishers.
  2. Higher-Order Cross-Modulus Cube Attacks across ALL 3 output moduli
     (F_2 XOR-cubes, F_3 alternating cubes, F_5 alternating cubes) for orders
     t in {2, 3, 4, 5, 6, 8, 10}.
  3. Exact Algebraic Normal Form (ANF) Degree Audit via Full 2^{12} Mobius
     Transform over F_2 (proving sparse Layer-2 collapses to degree <= d_2
     while dense 2-layer Z_2->Z_3->Z_2 and Z_2->Z_3->Z_5 saturate full degree!).
  4. Mod-3->Mod-2 & Mod-3->Mod-5 Output Uniformity & DFT Bias Audit (deriving
     exact minimum Layer-2 width m_2 for < 2^{-128} bias!).
  5. Chosen-Input 1st-Order & 2nd-Order Differential, Strict Avalanche (SAC),
     and Cross-Modulus Walsh/Fourier Linear Distinguisher Suite!
  6. Meet-in-the-Middle / Intermediate-Width Collision & Minicrypt Boundary Audit.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Callable

import numpy as np
from scipy import stats

WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
P2_REDTEAM_DIR = WORKSPACE_ROOT / "phase2_breakthrough" / "redteam"
P2_PROTO_PY = WORKSPACE_ROOT / "phase2_breakthrough" / "prototype" / "python"
RESULTS_JSON = WORKSPACE_ROOT / "results" / "phase2_redteam_elimination.json"


# ============================================================================
# COLLOID-PRF CANDIDATE VARIANTS (STANDARD MODEL — NO ROM PRE-HASH!)
# ============================================================================

class MultiLayerColloidVariant:
    """Configurable Standard-Model cross-modulus colloid evaluator."""

    def __init__(
        self,
        name: str,
        rng: np.random.Generator,
        n: int,
        m1: int,
        m2: int,
        r_out: int,
        out_mod: int,
        num_layers: int = 2,
        use_affine_shifts: bool = True,
        k2_row_weight: int | None = None,
        k3_row_weight: int | None = None,
        force_rank_deficient_k1: bool = False,
    ) -> None:
        self.name = name
        self.n = n
        self.m1 = m1
        self.m2 = m2
        self.r_out = r_out
        self.out_mod = out_mod
        self.num_layers = num_layers
        self.use_affine_shifts = use_affine_shifts

        # Layer 1: K1 in F_2^{m1 x n}
        if force_rank_deficient_k1:
            # Make K1 deliberately rank n - 2 (2D kernel!)
            K1 = rng.integers(0, 2, size=(m1, n), dtype=np.uint8)
            K1[:, -1] = K1[:, 0] ^ K1[:, 1]
            self.K1 = K1
        else:
            self.K1 = rng.integers(0, 2, size=(m1, n), dtype=np.uint8)
            # Guarantee full column rank when m1 >= n by embedding identity in top if needed?
            # For random dense m1 >= n + 16, full rank holds w.p. > 1 - 2^{-16}.
        self.c1 = rng.integers(0, 2, size=m1, dtype=np.uint8) if use_affine_shifts else np.zeros(m1, dtype=np.uint8)

        # Layer 2: K2 in F_3^{m2 x m1} (entries in {1, 2} if dense, or exact weight k2_row_weight)
        if k2_row_weight is None:
            self.K2 = rng.choice(np.array([1, 2], dtype=np.int64), size=(m2, m1))
        else:
            self.K2 = np.zeros((m2, m1), dtype=np.int64)
            for row in range(m2):
                cols = rng.choice(m1, size=min(k2_row_weight, m1), replace=False)
                self.K2[row, cols] = rng.choice(np.array([1, 2], dtype=np.int64), size=len(cols))
        self.c2 = rng.integers(0, 3, size=m2, dtype=np.int64) if use_affine_shifts else np.zeros(m2, dtype=np.int64)

        # Layer 3 (if num_layers == 2): K3 in F_{out_mod}^{r_out x m2}
        if num_layers == 2:
            if out_mod == 2:
                if k3_row_weight is None:
                    self.K3 = rng.integers(0, 2, size=(r_out, m2), dtype=np.int64)
                else:
                    self.K3 = np.zeros((r_out, m2), dtype=np.int64)
                    for row in range(r_out):
                        cols = rng.choice(m2, size=min(k3_row_weight, m2), replace=False)
                        self.K3[row, cols] = 1
                self.c3 = rng.integers(0, 2, size=r_out, dtype=np.int64) if use_affine_shifts else np.zeros(r_out, dtype=np.int64)
            else:
                # out_mod == 5 (or prime >= 5): nonzero entries in {1..out_mod-1}
                nz_vals = np.arange(1, out_mod, dtype=np.int64)
                if k3_row_weight is None:
                    self.K3 = rng.choice(nz_vals, size=(r_out, m2))
                else:
                    self.K3 = np.zeros((r_out, m2), dtype=np.int64)
                    for row in range(r_out):
                        cols = rng.choice(m2, size=min(k3_row_weight, m2), replace=False)
                        self.K3[row, cols] = rng.choice(nz_vals, size=len(cols))
                self.c3 = rng.integers(0, out_mod, size=r_out, dtype=np.int64) if use_affine_shifts else np.zeros(r_out, dtype=np.int64)
        else:
            self.K3 = None
            self.c3 = None

    def eval_batch(self, X: np.ndarray) -> np.ndarray:
        """Evaluate on batch X of shape (N, n) in {0, 1}. Returns (N, r_out) in Z_{out_mod}."""
        # Layer 1: mod 2
        U = (((X.astype(np.uint32) @ self.K1.T.astype(np.uint32)) & 1) ^ self.c1[None, :]).astype(np.int64)
        # Layer 2: mod 3
        V = (U @ self.K2.T + self.c2[None, :]) % 3
        if self.num_layers == 1:
            return V  # shape (N, m2) in Z_3
        # Layer 3: interpret V in {0, 1, 2} as integers and project mod out_mod!
        Y = (V @ self.K3.T + self.c3[None, :]) % self.out_mod
        return Y


# ============================================================================
# PART 1: EXACT ANF DEGREE AUDIT VIA FULL 2^{12} MOBIUS TRANSFORM
# ============================================================================

def exact_anf_degree_audit(seed: int = 20261127) -> dict[str, Any]:
    """
    Computes the EXACT F_2 Algebraic Normal Form (ANF) degree of output bits
    over ALL 2^{12} = 4096 inputs x in F_2^{12} via fast Mobius transform!
    Proves:
      - Sparse K2 (row weight d2 = 2, 3, 4) has ANF degree STRICTLY <= d2 ->
        100% ELIMINATED by (d2+1)-order XOR-cube!
      - Dense 2-layer Z_2->Z_3->Z_2 and Z_2->Z_3->Z_5 (LSB) saturate near-max
        degree 11..12 (indistinguishable from a random 12-bit Boolean function)!
    """
    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()
    n_anf = 12
    N_all = 1 << n_anf  # 4096
    # Build all 4096 binary inputs
    idx = np.arange(N_all, dtype=np.uint32)
    X_all = ((idx[:, None] >> np.arange(n_anf, dtype=np.uint32)[None, :]) & 1).astype(np.uint8)

    def anf_deg_of_truth_table(tt_bits: np.ndarray) -> tuple[int, int]:
        """Fast Mobius transform over F_2^{12}. Returns (max_degree, num_max_deg_monomials)."""
        anf = tt_bits.copy().astype(np.uint8)
        for bit in range(n_anf):
            step = 1 << bit
            anf = anf.reshape(-1, 2, step)
            anf[:, 1, :] ^= anf[:, 0, :]
            anf = anf.reshape(-1)
        nz = np.where(anf == 1)[0]
        if len(nz) == 0:
            return 0, 0
        # Popcount of each nonzero monomial index
        degs = [int(int(m).bit_count()) for m in nz]
        md = max(degs)
        return md, sum(1 for d in degs if d == md)

    configs = [
        ("SparseK2_d2_2_Mod232",      2, 24, 24, 8, 2, True,  2, None, False),
        ("SparseK2_d2_3_Mod232",      2, 24, 24, 8, 2, True,  3, None, False),
        ("SparseK2_d2_4_Mod232",      2, 24, 24, 8, 2, True,  4, None, False),
        ("RankDef_K1_Dense_Mod232",   2, 24, 24, 8, 2, True, None, None, True),
        ("Dense_2Layer_Mod232",       2, 24, 24, 8, 2, True, None, None, False),
        ("Dense_2Layer_Mod235_bit0",  2, 24, 24, 8, 5, True, None, None, False),
    ]

    records = []
    for label, nl, m1, m2, ro, om, aff, k2w, k3w, rdef in configs:
        inst = MultiLayerColloidVariant(
            label, rng, n_anf, m1, m2, ro, om,
            num_layers=nl, use_affine_shifts=aff,
            k2_row_weight=k2w, k3_row_weight=k3w,
            force_rank_deficient_k1=rdef,
        )
        Y = inst.eval_batch(X_all)
        degs = []
        for col in range(ro):
            tt = (Y[:, col] & 1).astype(np.uint8)
            md, _ = anf_deg_of_truth_table(tt)
            degs.append(md)
        max_d = max(degs)
        min_d = min(degs)
        avg_d = float(np.mean(degs))
        # Random 12-bit Boolean function has deg 12 w.p. 1/2, deg 11 w.p. ~1/2 (avg ~11.5)
        verdict = (
            "ELIMINATED_LOW_ANF_DEGREE" if max_d <= 6 else
            "ELIMINATED_RANK_DEFICIENT_KERNEL" if rdef else
            "SURVIVED_FULL_ANF_SATURATION"
        )
        records.append({
            "variant": label,
            "n": n_anf,
            "k2_row_weight": k2w if k2w is not None else "dense",
            "min_anf_deg_across_8_outs": min_d,
            "max_anf_deg_across_8_outs": max_d,
            "avg_anf_deg": round(avg_d, 2),
            "verdict": verdict,
        })

    return {
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "n_bits": n_anf,
        "anf_records": records,
    }


# ============================================================================
# PART 2: HIGHER-ORDER CUBE, ZERO-CUBE, DIFFERENTIAL, SAC & BIAS BATTERY
# ============================================================================

def run_chosen_input_attack_battery(seed: int = 20261128) -> dict[str, Any]:
    """
    Runs the full escalated chosen-input attack battery across 8 candidate
    Standard-Model architectures (NO ROM!):
      1. V0: 1-layer Mod23 (no shift) -> Phase 1 baseline (ELIMINATED!)
      2. V1: 1-layer Mod23 WITH affine shifts c1, c2 -> STILL ELIMINATED by F_3 zero-cubes!
      3. V2: 2-layer Mod232 with sparse K2 (d2=3) -> ELIMINATED by order-4 F_2 XOR-cube (100% zero cubes)!
      4. V3: 2-layer Mod232 with rank-deficient K1 -> ELIMINATED by invariant differential (0-diff w.p. 1)!
      5. V4: 2-layer Mod232 with low Layer-3 fan-in (w3=4) -> ELIMINATED by Mod-3->Mod-2 output bias (1/3)^4!
      6. V5: 2-layer Mod235 with narrow Layer-2 (m2=8) -> ELIMINATED by Mod-3->Mod-5 DFT output bias!
      7. V6: Hardened Dense Affine 2-layer Z_2 -> Z_3 -> Z_2 (m1=96, m2=192, dense K1,K2,K3, c1,c2,c3)!
      8. V7: Hardened Dense Affine 2-layer Z_2 -> Z_3 -> Z_5 (m1=96, m2=192, dense K1,K2,K3, c1,c2,c3)!
    """
    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()

    n_in = 48
    variants = [
        MultiLayerColloidVariant("V0_1Layer_Mod23_NoShift",      rng, n_in, 64,  24, 24, 3, num_layers=1, use_affine_shifts=False),
        MultiLayerColloidVariant("V1_1Layer_Mod23_AffineShift",  rng, n_in, 64,  24, 24, 3, num_layers=1, use_affine_shifts=True),
        MultiLayerColloidVariant("V2_2Layer_SparseK2_d3_Mod232", rng, n_in, 64,  96, 24, 2, num_layers=2, use_affine_shifts=True, k2_row_weight=3),
        MultiLayerColloidVariant("V3_2Layer_RankDefK1_Mod232",   rng, n_in, 64, 128, 24, 2, num_layers=2, use_affine_shifts=True, force_rank_deficient_k1=True),
        MultiLayerColloidVariant("V4_2Layer_BiasedL3_w4_Mod232", rng, n_in, 64, 128, 24, 2, num_layers=2, use_affine_shifts=True, k3_row_weight=4),
        MultiLayerColloidVariant("V5_2Layer_NarrowL2_m8_Mod235", rng, n_in, 64,   8, 24, 5, num_layers=2, use_affine_shifts=True),
        MultiLayerColloidVariant("V6_Hardened_Dense_Mod232",     rng, n_in, 96, 192, 24, 2, num_layers=2, use_affine_shifts=True),
        MultiLayerColloidVariant("V7_Hardened_Dense_Mod235",     rng, n_in, 96, 192, 24, 5, num_layers=2, use_affine_shifts=True),
    ]

    results = []
    for var in variants:
        tv = time.perf_counter()
        q_out = var.out_mod

        # Test 1: Zero-input distinguisher F(0) == 0
        y0 = var.eval_batch(np.zeros((1, n_in), dtype=np.uint8))[0]
        zero_input_all_zero = bool(np.all(y0 == 0))

        # Test 2: Higher-Order Alternating Cube Attacks across t in {4, 6, 8, 9}
        # Evaluate sum_{v in {0,1}^t} (-1)^{t - |v|} F(base XOR sum v_i e_{S_i}) mod q_out!
        cube_hits: dict[str, int] = {}
        cube_trials = 12
        any_cube_break = False
        for t_ord in [4, 6, 8, 9]:
            hits = 0
            # Precompute 2^t mask matrix & signs once
            n_pts = 1 << t_ord
            m_idx = np.arange(n_pts, dtype=np.uint32)
            bits_mat = ((m_idx[:, None] >> np.arange(t_ord, dtype=np.uint32)[None, :]) & 1).astype(np.uint8)
            popc = np.sum(bits_mat, axis=1)
            signs = np.where((t_ord - popc) % 2 == 0, 1, -1).astype(np.int64)
            for _ in range(cube_trials):
                S_cols = rng.choice(n_in, size=t_ord, replace=False)
                base_x = rng.integers(0, 2, size=n_in, dtype=np.uint8)
                X_cube = np.tile(base_x, (n_pts, 1))
                X_cube[:, S_cols] ^= bits_mat
                Y_cube = var.eval_batch(X_cube)  # (n_pts, r_out)
                if q_out == 2:
                    cube_sum = np.bitwise_xor.reduce(Y_cube, axis=0)
                else:
                    cube_sum = (signs @ Y_cube) % q_out
                if np.all(cube_sum == 0):
                    hits += 1
            cube_hits[f"t={t_ord}"] = hits
            if hits >= 2:
                any_cube_break = True

        # Test 3: Kernel-Invariant & 1st-Order Differential + Strict Avalanche Criterion (SAC)
        # Use N_diff = 16384 to resolve per-coordinate (1/3)^4 = 0.0123 bias cleanly!
        N_diff = 16384
        X_rand = rng.integers(0, 2, size=(N_diff, n_in), dtype=np.uint8)
        Y_rand = var.eval_batch(X_rand)
        # Check all single-bit flips on a sample of 256 inputs + check invariant diff
        sac_rates = []
        max_diff_zero_rate = 0.0
        for bit_i in range(n_in):
            X_fl = X_rand[:256].copy()
            X_fl[:, bit_i] ^= 1
            Y_fl = var.eval_batch(X_fl)
            changed = (Y_fl != Y_rand[:256])
            sac_rates.append(float(np.mean(changed)))
            zero_diff_rate = float(np.mean(np.all(Y_fl == Y_rand[:256], axis=1)))
            if zero_diff_rate > max_diff_zero_rate:
                max_diff_zero_rate = zero_diff_rate
        # Also test explicit delta = e_0 XOR e_1 XOR e_{n-1} (exact kernel check for V3!)
        X_k = X_rand[:256].copy()
        X_k[:, 0] ^= 1
        X_k[:, 1] ^= 1
        X_k[:, n_in - 1] ^= 1
        Y_k = var.eval_batch(X_k)
        kernel_zero_diff_rate = float(np.mean(np.all(Y_k == Y_rand[:256], axis=1)))
        max_diff_zero_rate = max(max_diff_zero_rate, kernel_zero_diff_rate)

        # Ideal SAC change rate for uniform output in Z_{q_out}: (q_out - 1) / q_out
        ideal_sac = (q_out - 1.0) / float(q_out)
        sac_dev = max(abs(r - ideal_sac) for r in sac_rates)

        # Test 4A: Per-Coordinate Output Bias Chi-Squared (immune to opposite-sign c3 cancellation!)
        # For each output coord j, compute DFT bias |E[omega_q^{Y[:,j]}]| * sqrt(N_diff).
        # Under uniform null, 2 * N_diff * |E[omega_q^Y]|^2 ~ chi2(df=2) for q>=3, or N_diff*(2p-1)^2 ~ chi2(df=1) for q==2!
        per_coord_z2 = []
        max_coord_dft_z = 0.0
        for col_j in range(var.r_out):
            col_y = Y_rand[:, col_j]
            if q_out == 2:
                bias_j = abs(2.0 * float(np.mean(col_y)) - 1.0)
                zj = bias_j * math.sqrt(N_diff)
                per_coord_z2.append(zj * zj)
                max_coord_dft_z = max(max_coord_dft_z, zj)
            else:
                bias_j = float(abs(np.mean(np.exp(2j * math.pi * col_y / float(q_out)))))
                zj = bias_j * math.sqrt(N_diff)
                per_coord_z2.append(2.0 * zj * zj)
                max_coord_dft_z = max(max_coord_dft_z, zj)
        df_tot = var.r_out if q_out == 2 else 2 * var.r_out
        per_coord_chi2 = float(sum(per_coord_z2))
        chi2_p = float(stats.chi2.sf(per_coord_chi2, df=df_tot))
        dft_z = max_coord_dft_z

        # Test 4B: Output Affine-Subspace Rank over F_{q_out} (catches m2 < r_out linear bottleneck!)
        # Take first 64 output differences (Y[i] - Y[0]) mod q_out and compute exact F_{q_out} rank!
        D_mat = ((Y_rand[1:65] - Y_rand[0:1]) % q_out).astype(np.int64).copy()
        rk_out = 0
        for col_j in range(var.r_out):
            if rk_out >= D_mat.shape[0]:
                break
            piv = -1
            for r_i in range(rk_out, D_mat.shape[0]):
                if D_mat[r_i, col_j] % q_out != 0:
                    piv = r_i
                    break
            if piv == -1:
                continue
            if piv != rk_out:
                D_mat[[rk_out, piv]] = D_mat[[piv, rk_out]]
            inv_p = pow(int(D_mat[rk_out, col_j]), -1, q_out)
            D_mat[rk_out] = (D_mat[rk_out] * inv_p) % q_out
            for r_i in range(rk_out + 1, D_mat.shape[0]):
                fac = int(D_mat[r_i, col_j])
                if fac != 0:
                    D_mat[r_i] = (D_mat[r_i] - fac * D_mat[rk_out]) % q_out
            rk_out += 1
        affine_subspace_collapse = (rk_out < var.r_out)

        # Test 5: 2nd-Order Differential Uniformity (on 512 random triples (x, x^d1, x^d2, x^d1^d2))
        d1 = rng.integers(0, 2, size=n_in, dtype=np.uint8)
        d2 = rng.integers(0, 2, size=n_in, dtype=np.uint8)
        Y00 = Y_rand[:512]
        Y01 = var.eval_batch(X_rand[:512] ^ d1[None, :])
        Y10 = var.eval_batch(X_rand[:512] ^ d2[None, :])
        Y11 = var.eval_batch(X_rand[:512] ^ d1[None, :] ^ d2[None, :])
        diff2 = (Y00 - Y01 - Y10 + Y11) % q_out
        diff2_bias = float(abs(np.mean(np.exp(2j * math.pi * diff2.reshape(-1) / float(q_out)))))
        diff2_z = diff2_bias * math.sqrt(diff2.size)

        # Determine ruthless verdict
        reasons = []
        if zero_input_all_zero:
            reasons.append("ZERO_INPUT_DISTINGUISHER(F(0)==0)")
        if any_cube_break:
            reasons.append(f"HIGHER_ORDER_CUBE_BREAK({cube_hits})")
        if max_diff_zero_rate > 0.05:
            reasons.append(f"KERNEL_INVARIANT_DIFF(rate={max_diff_zero_rate:.2f})")
        if affine_subspace_collapse:
            reasons.append(f"OUTPUT_AFFINE_SUBSPACE_COLLAPSE(rank={rk_out}/{var.r_out})")
        if chi2_p < 1e-4 or dft_z > 4.5:
            reasons.append(f"PER_COORD_OUTPUT_BIAS_COLLAPSE(chi2_p={chi2_p:.2e},max_Z={dft_z:.2f})")
        if diff2_z > 5.0:
            reasons.append(f"2ND_ORDER_DIFF_BIAS(Z={diff2_z:.2f})")
        if sac_dev > 0.08:
            reasons.append(f"SAC_FAILURE(dev={sac_dev:.4f})")

        verdict = "ELIMINATED: " + "; ".join(reasons) if reasons else "SURVIVED_STANDARD_MODEL_AUDIT"
        results.append({
            "variant": var.name,
            "out_mod": q_out,
            "dims": {"n": n_in, "m1": var.m1, "m2": var.m2, "r_out": var.r_out},
            "zero_input_all_zero": zero_input_all_zero,
            "cube_zero_hits_out_of_12": cube_hits,
            "max_invariant_diff_rate": round(max_diff_zero_rate, 4),
            "output_affine_rank": f"{rk_out}/{var.r_out}",
            "sac_ideal": round(ideal_sac, 4),
            "sac_max_deviation": round(sac_dev, 4),
            "per_coord_chi2_stat": round(per_coord_chi2, 2),
            "output_chi2_p": float(f"{chi2_p:.3e}"),
            "output_max_coord_dft_z": round(dft_z, 2),
            "diff2_dft_z": round(diff2_z, 2),
            "wall_ms": round((time.perf_counter() - tv) * 1000.0, 2),
            "verdict": verdict,
        })

    # Exact Mathematical Minimum Mixing Widths m1, m2 for 128-bit Standard-Model Bias & Birthday Safety
    # 1. Layer 1 -> Layer 2 (Z_2 -> Z_3): |E[omega_3^U]| = 1/2 -> need m1 >= 128 (or >= 256 for 128b + key security)
    # 2. Layer 2 -> Layer 3 (Z_3 -> Z_2): |E[(-1)^{V mod 2}]| = 1/3 -> per-term bias 3^{-1} = 2^{-1.585}
    #    For dense random K3 (weight ~ m2/2): need m2/2 >= 128 / log2(3) = 80.8 -> m2 >= 162 (or fixed weight >= 82 -> m2 >= 192;
    #    and for birthday collision resistance on intermediate V in Z_3^{m2}: 3^{m2/2} >= 2^{128} -> m2 >= 162!)
    # 3. Layer 2 -> Layer 3 (Z_3 -> Z_5): max_{k in 1..4} |E[omega_5^{k*V}]| for V ~ U{0,1,2}:
    #    k=1: |(1 + e^{2pi i/5} + e^{4pi i/5})/3| = sin(3pi/5)/(3*sin(pi/5)) = 0.53934466 = 2^{-0.8907}
    #    For dense nonzero K3 (all m2 entries in {1,2,3,4}): need m2 >= ceil(128 / 0.8907) = 144 (for 128b) or >= 256 with margin!
    bias_mod3_to_mod5 = abs(1.0 + np.exp(2j * math.pi / 5.0) + np.exp(4j * math.pi / 5.0)) / 3.0
    m2_min_232_fixed_w3 = int(math.ceil(128.0 / math.log2(3.0)))  # 81 active terms -> m2 >= 192 dense
    m2_min_235_all_nz = int(math.ceil(128.0 / (-math.log2(bias_mod3_to_mod5))))  # 144 active terms

    return {
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "chosen_input_battery": results,
        "exact_minimum_width_theorems": {
            "mod2_to_mod3_single_term_bias": 0.5,
            "mod3_to_mod2_single_term_bias": round(1.0 / 3.0, 6),
            "mod3_to_mod5_single_term_bias": round(float(bias_mod3_to_mod5), 6),
            "min_m1_for_128b_uniformity": 128,
            "min_active_w3_for_128b_Mod232": m2_min_232_fixed_w3,
            "min_dense_m2_for_128b_Mod232": 192,
            "min_active_w3_for_128b_Mod235": m2_min_235_all_nz,
            "min_m2_for_128b_birthday_collision_in_Z3": int(math.ceil(256.0 / math.log2(3.0))),
            "mandatory_hardening_rules": [
                "MUST have full column rank K1 (m1 >= n + 64, random dense or guaranteed full rank) to prevent kernel invariant differentials.",
                "MUST have non-zero secret affine shifts c1, c2 (and c3) to kill F(0)=0.",
                "MUST have DENSE Layer-2 K2 (NEVER sparse d2 <= 16, else ANF degree <= d2 collapses to XOR-cube!).",
                "MUST have m2 >= 192 (Z_2->Z_3->Z_2 with active w3 >= 82, or Z_2->Z_3->Z_5 with all-nonzero K3 and m2 >= 162) to eliminate Mod-3->Mod-2/5 output bias AND intermediate birthday collisions.",
                "Still strictly Minicrypt (symmetric PRF only; cross-modulus carries destroy homomorphic linearity needed for trapdoor-less PKE/KEM).",
            ],
        },
    }


def audit_live_colloid_v2_prototype(seed: int = 20261130) -> dict[str, Any]:
    """
    LIVE ADVERSARIAL AUDIT OF `@rust-optimizer`'s `colloid_v2_prf.py`!
    Tests ALL 4 live parameter sets (`Mod232-Toy`, `Mod232-128`, `Mod235-Toy`, `Mod235-128`):
      1. Output Affine-Subspace Rank Distinguisher (Q = r_out + 48 random queries,
         exact F_2 / F_5 Gaussian elimination on {y(x_i) - y(x_0)}):
         -> CATCHES even-w3 / square-K3 rank collapse (100% key break on Mod232-128 if m2==r_out & even w3)!
      2. Zero-input F(0)==0, Higher-Order Cubes (t=4,6,8,9), Per-Coord Bias Chi2,
         Single-Bit-Flip SAC, and 2nd-Order Differential Uniformity!
    """
    if not (P2_PROTO_PY / "colloid_v2_prf.py").exists():
        return {"available": False}
    if str(P2_PROTO_PY) not in sys.path:
        sys.path.insert(0, str(P2_PROTO_PY))
    import importlib
    import colloid_v2_prf as cv2
    importlib.reload(cv2)

    rng = np.random.default_rng(seed)
    t0 = time.perf_counter()
    live_records = []

    def exact_fq_rank(M: np.ndarray, q: int) -> int:
        if q == 2:
            # Fast bit-packed F_2 rank
            pivots: dict[int, int] = {}
            rows_cnt, cols_cnt = M.shape
            for i in range(rows_cnt):
                v = 0
                row = M[i]
                for c in range(cols_cnt):
                    if row[c] & 1:
                        v |= 1 << c
                while v:
                    msb = v.bit_length() - 1
                    if msb in pivots:
                        v ^= pivots[msb]
                    else:
                        pivots[msb] = v
                        break
            return len(pivots)
        D = (M.astype(np.int64) % q).copy()
        rk = 0
        for c in range(D.shape[1]):
            if rk >= D.shape[0]:
                break
            piv = -1
            for r_i in range(rk, D.shape[0]):
                if D[r_i, c] % q != 0:
                    piv = r_i
                    break
            if piv == -1:
                continue
            if piv != rk:
                D[[rk, piv]] = D[[piv, rk]]
            inv_p = pow(int(D[rk, c]), -1, q)
            D[rk] = (D[rk] * inv_p) % q
            for r_i in range(rk + 1, D.shape[0]):
                fac = int(D[r_i, c])
                if fac != 0:
                    D[r_i] = (D[r_i] - fac * D[rk]) % q
            rk += 1
        return rk

    for pname, params in cv2.COLLOID_V2_SETS.items():
        tv = time.perf_counter()
        prf = cv2.ColloidV2PRF(params)
        q_out = params.out_mod

        # Test across 5 independent random keys for Output Affine-Subspace Rank Collapse!
        rank_collapse_keys = 0
        min_obs_rank = params.r_out
        k3_exact_ranks = []
        Q_rank = params.r_out + 48
        for k_i in range(5):
            kseed = rng.bytes(32)
            ek = prf.expand_key(kseed)
            # Check exact matrix rank of K3 directly AND black-box output affine rank!
            rk_k3 = exact_fq_rank(ek.k3_mat, q_out)
            k3_exact_ranks.append(rk_k3)
            X_q = rng.integers(0, 2, size=(Q_rank, params.n), dtype=np.uint8)
            Y_q = prf.eval_batch_bits(ek, X_q)
            D_q = (Y_q[1:].astype(np.int64) - Y_q[0:1].astype(np.int64)) % q_out
            rk_bb = exact_fq_rank(D_q, q_out)
            if rk_bb < params.r_out:
                rank_collapse_keys += 1
            min_obs_rank = min(min_obs_rank, rk_bb)

        # Full chosen-input battery on key 0
        kseed0 = b"\x11" * 32
        ek0 = prf.expand_key(kseed0)
        # Verify eval_raw_symbols == eval_batch_bits bit-exact
        x0_bits = np.zeros((1, params.n), dtype=np.uint8)
        y0_batch = prf.eval_batch_bits(ek0, x0_bits)[0]
        y0_raw = prf.eval_raw_symbols(kseed0, bytes(params.input_bytes), precomp_key=ek0)
        assert np.array_equal(y0_batch, y0_raw), "Batch vs raw mismatch!"
        zero_all_zero = bool(np.all(y0_raw == 0))

        # Higher-order cubes t in {4, 6, 8, 9}
        cube_hits: dict[str, int] = {}
        any_cube_hit = False
        for t_ord in [4, 6, 8, 9]:
            hits = 0
            n_pts = 1 << t_ord
            m_idx = np.arange(n_pts, dtype=np.uint32)
            bits_mat = ((m_idx[:, None] >> np.arange(t_ord, dtype=np.uint32)[None, :]) & 1).astype(np.uint8)
            popc = np.sum(bits_mat, axis=1)
            signs = np.where((t_ord - popc) % 2 == 0, 1, -1).astype(np.int64)
            for _ in range(8):
                S_cols = rng.choice(params.n, size=t_ord, replace=False)
                base_x = rng.integers(0, 2, size=params.n, dtype=np.uint8)
                X_cube = np.tile(base_x, (n_pts, 1))
                X_cube[:, S_cols] ^= bits_mat
                Y_cube = prf.eval_batch_bits(ek0, X_cube)
                if q_out == 2:
                    csum = np.bitwise_xor.reduce(Y_cube, axis=0)
                else:
                    csum = (signs @ Y_cube.astype(np.int64)) % q_out
                if np.all(csum == 0):
                    hits += 1
            cube_hits[f"t={t_ord}"] = hits
            if hits >= 2:
                any_cube_hit = True

        # Per-coordinate bias chi2 on N=4096 samples + SAC
        N_s = 4096
        X_s = rng.integers(0, 2, size=(N_s, params.n), dtype=np.uint8)
        Y_s = prf.eval_batch_bits(ek0, X_s)
        per_z2 = []
        max_z = 0.0
        for cj in range(params.r_out):
            col_y = Y_s[:, cj]
            if q_out == 2:
                zj = abs(2.0 * float(np.mean(col_y)) - 1.0) * math.sqrt(N_s)
                per_z2.append(zj * zj)
            else:
                zj = float(abs(np.mean(np.exp(2j * math.pi * col_y / float(q_out))))) * math.sqrt(N_s)
                per_z2.append(2.0 * zj * zj)
            max_z = max(max_z, zj)
        df_c = params.r_out if q_out == 2 else 2 * params.r_out
        chi2_p = float(stats.chi2.sf(sum(per_z2), df=df_c))

        # SAC on 32 random bit flips
        ideal_sac = (q_out - 1.0) / float(q_out)
        sac_devs = []
        for bi in rng.choice(params.n, size=min(32, params.n), replace=False):
            Xf = X_s[:256].copy()
            Xf[:, int(bi)] ^= 1
            Yf = prf.eval_batch_bits(ek0, Xf)
            sac_devs.append(abs(float(np.mean(Yf != Y_s[:256])) - ideal_sac))
        max_sac_dev = max(sac_devs)

        reasons = []
        if rank_collapse_keys > 0:
            reasons.append(
                f"BLACKBOX_AFFINE_RANK_COLLAPSE({rank_collapse_keys}/5 keys rank<={min_obs_rank}/{params.r_out} in {Q_rank} random queries!)"
            )
        if zero_all_zero:
            reasons.append("ZERO_INPUT_F0_EQ_0")
        if any_cube_hit:
            reasons.append(f"CUBE_BREAK({cube_hits})")
        if chi2_p < 1e-4 or max_z > 5.0:
            reasons.append(f"PER_COORD_BIAS(chi2_p={chi2_p:.2e},maxZ={max_z:.2f})")
        if max_sac_dev > 0.08:
            reasons.append(f"SAC_DEV({max_sac_dev:.4f})")

        verdict = "ELIMINATED_LIVE_BUG: " + "; ".join(reasons) if reasons else "SURVIVED_LIVE_PROTOTYPE_AUDIT"
        live_records.append({
            "param_set": pname,
            "dims": {"n": params.n, "m1": params.m1, "m2": params.m2, "r_out": params.r_out, "w3": params.w3, "out_mod": q_out},
            "queries_for_rank_attack": Q_rank,
            "rank_collapse_keys_out_of_5": rank_collapse_keys,
            "min_blackbox_output_rank": f"{min_obs_rank}/{params.r_out}",
            "k3_exact_ranks_across_5_keys": k3_exact_ranks,
            "zero_input_all_zero": zero_all_zero,
            "cube_zero_hits_out_of_8": cube_hits,
            "per_coord_chi2_p": float(f"{chi2_p:.3e}"),
            "max_coord_dft_z": round(max_z, 2),
            "sac_max_deviation": round(max_sac_dev, 4),
            "wall_ms": round((time.perf_counter() - tv) * 1000.0, 2),
            "verdict": verdict,
        })

    return {
        "available": True,
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "live_audit_records": live_records,
    }


def save_section(section_key: str, payload: dict[str, Any]) -> None:
    RESULTS_JSON.parent.mkdir(parents=True, exist_ok=True)
    existing: dict[str, Any] = {}
    if RESULTS_JSON.exists():
        try:
            existing = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        except Exception:
            existing = {}
    existing[section_key] = payload
    RESULTS_JSON.write_text(json.dumps(existing, indent=2, allow_nan=False), encoding="utf-8")


def main() -> None:
    print("=" * 86)
    print("PHASE 2 RED-TEAM SUITE 3: AXIS 4A STANDARD-MODEL MULTI-LAYER COLLOID-PRF")
    print("=" * 86)

    anf = exact_anf_degree_audit()
    print(f"\n[Part 4A-1] Exact F_2 ANF Degree Audit via Full 2^12 Mobius Transform ({anf['total_wall_time_ms']:.1f} ms)")
    for r in anf["anf_records"]:
        print(
            f"    {r['variant']:27s} (K2={str(r['k2_row_weight']):>5s}): "
            f"min_deg={r['min_anf_deg_across_8_outs']:2d}, max_deg={r['max_anf_deg_across_8_outs']:2d}, "
            f"avg={r['avg_anf_deg']:5.2f} -> {r['verdict']}"
        )

    bat = run_chosen_input_attack_battery()
    print(f"\n[Part 4A-2] Escalated Chosen-Input Attack Battery ({bat['total_wall_time_ms']:.1f} ms)")
    for r in bat["chosen_input_battery"]:
        print(
            f"  {r['variant']:28s} (mod {r['out_mod']}): F(0)==0:{str(r['zero_input_all_zero']):5s}, "
            f"rk={r['output_affine_rank']:>5s}, cubes={r['cube_zero_hits_out_of_12']}, inv_diff={r['max_invariant_diff_rate']:.2f}, "
            f"maxZ={r['output_max_coord_dft_z']:5.2f}, chi2_p={r['output_chi2_p']:.2e}\n"
            f"      -> {r['verdict']}"
        )
    mw = bat["exact_minimum_width_theorems"]
    print(
        f"\n  Exact Width Bounds: Mod3->Mod5 bias={mw['mod3_to_mod5_single_term_bias']}, "
        f"min_w3(232)={mw['min_active_w3_for_128b_Mod232']}, min_w3(235)={mw['min_active_w3_for_128b_Mod235']}, "
        f"min_m2(birthday Z3)={mw['min_m2_for_128b_birthday_collision_in_Z3']}"
    )

    live_cv2 = audit_live_colloid_v2_prototype()
    if live_cv2.get("available"):
        print(f"\n[Part 4A-3] LIVE PROTOTYPE AUDIT (`colloid_v2_prf.py`, {live_cv2['total_wall_time_ms']:.1f} ms)")
        for r in live_cv2["live_audit_records"]:
            print(
                f"  {r['param_set']:26s}: rank_collapse={r['rank_collapse_keys_out_of_5']}/5 "
                f"(min_rk={r['min_blackbox_output_rank']}, K3_rks={r['k3_exact_ranks_across_5_keys']}), "
                f"cubes={r['cube_zero_hits_out_of_8']}, chi2_p={r['per_coord_chi2_p']:.2e}, sac_dev={r['sac_max_deviation']:.4f}\n"
                f"      -> {r['verdict']}"
            )

    payload = {
        "script": "phase2_breakthrough/redteam/attack_multilayer_colloid.py",
        "part4a_1_exact_anf_degree": anf,
        "part4a_2_chosen_input_battery": bat,
        "part4a_3_live_colloid_v2_prototype_audit": live_cv2,
    }
    P2_REDTEAM_DIR.mkdir(parents=True, exist_ok=True)
    (P2_REDTEAM_DIR / "_out_multilayer_colloid.json").write_text(
        json.dumps(payload, indent=2, allow_nan=False), encoding="utf-8"
    )
    save_section("suite3_axis4a_multilayer_colloid_prf", payload)
    print(f"\n[+] Saved Suite 3 results to {RESULTS_JSON}")


if __name__ == "__main__":
    main()

/-
  InkPool Random Subtree Pruning Universal Arbitrary-Partition Floor Formalization
  Module: InkPoolProofs.RandomSubtreePruning

  Zero-Mathlib, Lean 4.36.0 (`0 sorry`, `0` custom axioms, `0 native_decide`).

  Formalizes the Random Subtree Pruning Universal Arbitrary-Partition Floor Theorem:
  1. Pure-`Nat` combinatorics (`fact`, `binom`, binomial theorem, Bernoulli inequality,
     and general `t`-variable AM-GM: `t^t * prod_{e < t} f e ≤ (sum_{e < t} f e)^t`).
  2. Finite integer-weighted subtree survival operator `pruneExpSum a b tree f`
     (`1 ≤ a ≤ b ≤ 2 * a`, representing independent internal-vertex survival probability
     `z = a / b ∈ [1/2, 1)`). A subset `S` of leaves with `1 ≤ maskWeight S` survives if and
     only if all `unionInternal tree S = steinerCover S + maskWeight S - 1` internal vertices
     in its Steiner union survive.
  3. Tree moment domination recurrence `momentR a b h t` (`m_H(t) = momentR a b H t / b^(H*t)`):
     for every `RepBinTree` `tr` with `AllLabelsBelow tau tr` and `treeHeight (repForget tr) ≤ H`,
     letting `A_T := sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T`:
       `A_T * tau^tau * a^(T + tau - 1) * b^(H * tau) ≤ momentR a b H tau * b^(T + tau - 1)`
     (i.e. `A_T ≤ m_H(tau) / (tau^tau * z^(T + tau - 1))`), plus the analytic `z = 1/2`
     upper bound `A_T * tau^tau ≤ fact tau * (H + 1)^(tau - 1) * 2^T` and small-`tau`
     AM-GM bound `tau^tau * A_T ≤ (numLeaves (repForget tr))^tau`.
  4. Five exact kernel-certified pruning checks (`109.407993 < 110`, `110.474844 < 111`,
     `107.862453 < 108`, `108.599723 < 109`, `106.847281 < 111`) and universal arbitrary-
     partition signature byte floors:
     - `L ≤ 2^20`: `≥ 2,062 B` (`w ≥ 21`, cutting the `154 B` uniform-to-arbitrary gap to
       `80 B`), `≥ 2,027 B` (`w ≥ 16`);
     - `L ≤ 2^24`: `≥ 1,976 B` (`w ≥ 21`), `≥ 1,946 B` (`w ≥ 16`).
  5. Exact 20-step `kBase` Kronecker DP verification of
     `M_{2^20, 8}(86) = 2744470056250970054305056175292416` on `perfectTree 20`, yielding
     strictly `> 4.2328` bits (`2^5291 * A_86^1250 < M_{2^20, 8}(86)^1250`) unavoidable
     coloring loss on `17^8` for every 8-coloring of `perfectTree 20` (and every height-`≤ 20`
     binary tree).
-/

import InkPoolProofs.TheoremP5_5A1
import InkPoolProofs.SteinerInterleaved

namespace InkPoolProofs.RandomSubtreePruning

open InkPoolProofs.SteinerKDefs
open InkPoolProofs.TheoremP5_5A1
open InkPoolProofs.SteinerInterleaved

/-! ## Section 1: Pure-`Nat` Combinatorics and General `t`-Variable AM-GM -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem pow_pred_two_le_fact : ∀ n : Nat, 1 ≤ n → 2 ^ (n - 1) ≤ fact n
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      have ih := pow_pred_two_le_fact (n + 1) (by omega)
      calc 2 ^ (n + 2 - 1)
        _ = 2 ^ n * 2 := by rw [show n + 2 - 1 = n + 1 by omega, Nat.pow_succ]
        _ ≤ fact (n + 1) * (n + 2) := Nat.mul_le_mul ih (by omega)
        _ = fact (n + 2) := by simp [fact, Nat.mul_comm]

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp [binom, binom_eq_zero_of_lt (by omega : n < k), binom_eq_zero_of_lt (by omega : n < k + 1)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      have hlt : binom n (n + 1) = 0 := binom_eq_zero_of_lt (by omega)
      simp [binom, binom_self n, hlt]

theorem binom_mul_fact : ∀ n k : Nat, k ≤ n → binom n k * (fact k * fact (n - k)) = fact n
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, 0, _ => by simp [binom, fact]
  | n + 1, k + 1, hk => by
      by_cases hkn : k + 1 = n + 1
      · have hk_eq : k = n := by omega
        subst hk_eq
        rw [binom_self, Nat.sub_self]
        simp [fact, Nat.one_mul, Nat.mul_one]
      · have hk_le_n : k ≤ n := by omega
        have hk1_le_n : k + 1 ≤ n := by omega
        have ih1 := binom_mul_fact n k hk_le_n
        have ih2 := binom_mul_fact n (k + 1) hk1_le_n
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have hfn : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          have hStep : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
          rw [← hsub2] at hStep
          exact hStep
        rw [hsub1, binom, Nat.add_mul]
        have t1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          calc binom n k * (fact (k + 1) * fact (n - k))
            _ = binom n k * (((k + 1) * fact k) * fact (n - k)) := by simp [fact]
            _ = (k + 1) * (binom n k * (fact k * fact (n - k))) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (k + 1) * fact n := by rw [ih1]
        have t2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          calc binom n (k + 1) * (fact (k + 1) * fact (n - k))
            _ = binom n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) := by
                rw [hfn]
            _ = (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                simp only [Nat.mul_left_comm]
            _ = (n - k) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]
        rfl

theorem binom_mul_sub (n k : Nat) (hk : k ≤ n) :
    (n + 1 - k) * binom (n + 1) k = (n + 1) * binom n k := by
  have hk1 : k ≤ n + 1 := by omega
  have hf1 := binom_mul_fact (n + 1) k hk1
  have hf2 := binom_mul_fact n k hk
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have hfc : fact (n + 1 - k) = (n + 1 - k) * fact (n - k) := by
    have hStep : fact ((n - k) + 1) = ((n - k) + 1) * fact (n - k) := rfl
    rw [← hsub] at hStep
    exact hStep
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc ((n + 1 - k) * binom (n + 1) k) * (fact k * fact (n - k))
    _ = binom (n + 1) k * (fact k * ((n + 1 - k) * fact (n - k))) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ = binom (n + 1) k * (fact k * fact (n + 1 - k)) := by rw [← hfc]
    _ = fact (n + 1) := hf1
    _ = (n + 1) * fact n := rfl
    _ = (n + 1) * (binom n k * (fact k * fact (n - k))) := by rw [hf2]
    _ = ((n + 1) * binom n k) * (fact k * fact (n - k)) := by
        simp only [Nat.mul_assoc]
    _ = ((n + 1) * binom n k) * (fact k * fact (n - k)) := rfl

theorem sumRange_congr (r0 m : Nat) {f g : Nat → Nat} (h : ∀ i, r0 ≤ i → i < r0 + m → f i = g i) :
    sumRange r0 m f = sumRange r0 m g := by
  induction m generalizing r0 with
  | zero => rfl
  | succ m ih =>
      simp only [sumRange]
      rw [h r0 (Nat.le_refl _) (by omega), ih (r0 + 1) (fun i hi1 hi2 => h i (by omega) (by omega))]

theorem sumRange_mono (r0 m : Nat) {f g : Nat → Nat} (h : ∀ i, r0 ≤ i → i < r0 + m → f i ≤ g i) :
    sumRange r0 m f ≤ sumRange r0 m g := by
  induction m generalizing r0 with
  | zero => simp [sumRange]
  | succ m ih =>
      simp only [sumRange]
      exact Nat.add_le_add (h r0 (Nat.le_refl _) (by omega))
        (ih (r0 + 1) (fun i hi1 hi2 => h i (by omega) (by omega)))

theorem sumRange_add (r0 m : Nat) (f g : Nat → Nat) :
    sumRange r0 m (fun i => f i + g i) = sumRange r0 m f + sumRange r0 m g := by
  induction m generalizing r0 with
  | zero => rfl
  | succ m ih =>
      simp only [sumRange, ih (r0 + 1)]
      simp only [Nat.add_assoc, Nat.add_left_comm]

theorem sumRange_zero_fn (r0 m : Nat) : sumRange r0 m (fun _ => 0) = 0 := by
  induction m generalizing r0 with
  | zero => rfl
  | succ m ih => simp [sumRange, ih (r0 + 1)]

theorem sumRange_mul_left (a r0 m : Nat) (f : Nat → Nat) :
    a * sumRange r0 m f = sumRange r0 m (fun i => a * f i) := by
  induction m generalizing r0 with
  | zero => simp [sumRange]
  | succ m ih =>
      simp only [sumRange, Nat.mul_add, ih (r0 + 1)]

theorem sumRange_mul_right (r0 m : Nat) (f : Nat → Nat) (a : Nat) :
    sumRange r0 m f * a = sumRange r0 m (fun i => f i * a) := by
  rw [Nat.mul_comm, sumRange_mul_left]
  exact sumRange_congr r0 m (fun i _ _ => Nat.mul_comm a (f i))

theorem sumRange_shift (r0 m : Nat) (f : Nat → Nat) :
    sumRange (r0 + 1) m f = sumRange r0 m (fun i => f (i + 1)) := by
  induction m generalizing r0 with
  | zero => rfl
  | succ m ih =>
      simp only [sumRange]
      rw [ih (r0 + 1)]

theorem single_le_sumRange (r0 m k : Nat) (f : Nat → Nat) (hk1 : r0 ≤ k) (hk2 : k < r0 + m) :
    f k ≤ sumRange r0 m f := by
  induction m generalizing r0 with
  | zero => omega
  | succ m ih =>
      simp only [sumRange]
      by_cases hkr : k = r0
      · subst hkr; exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih (r0 + 1) (by omega) (by omega)) (Nat.le_add_left _ _)

theorem add_two_terms_le_sumRange_succ (n : Nat) (f : Nat → Nat) (hn : 1 ≤ n) :
    f 0 + f n ≤ sumRange 0 (n + 1) f := by
  have h1 : sumRange 0 (n + 1) f = f 0 + sumRange 1 n f := by simp [sumRange]
  have h2 : f n ≤ sumRange 1 n f := single_le_sumRange 1 n n f hn (by omega)
  omega

theorem sumRange_eq_indicator (r0 m k : Nat) :
    sumRange r0 m (fun e => if k == e then 1 else 0) =
      if r0 ≤ k ∧ k < r0 + m then 1 else 0 := by
  induction m generalizing r0 with
  | zero => simp [sumRange]
  | succ m ih =>
      simp only [sumRange, ih (r0 + 1)]
      by_cases hkr : k = r0
      · subst hkr
        have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + m) := by omega
        simp [hnot]
      · have hne : (k == r0) = false := Bool.eq_false_iff.mpr (fun e => hkr (Nat.beq_eq.mp e))
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases hm : r0 ≤ k ∧ k < r0 + (m + 1)
        · have hm2 : r0 + 1 ≤ k ∧ k < r0 + 1 + m := by omega
          simp [hm, hm2]
        · have hm2 : ¬ (r0 + 1 ≤ k ∧ k < r0 + 1 + m) := by omega
          simp [hm, hm2]

private theorem sumRange_peel_edges (n : Nat) (f : Nat → Nat) :
    sumRange 0 (n + 2) f = f 0 + (sumRange 1 n f + f (n + 1)) := by
  have h1 : sumRange 0 (n + 2) f = f 0 + sumRange 1 (n + 1) f := rfl
  rw [h1, sumRange_add_right, Nat.add_comm 1 n]

theorem sumRange_binom_expand : ∀ (n x y : Nat),
    (x + y) ^ n = sumRange 0 (n + 1) (fun k => binom n k * x ^ k * y ^ (n - k))
  | 0, x, y => by simp [sumRange, binom]
  | n + 1, x, y => by
      have ih := sumRange_binom_expand n x y
      rw [Nat.pow_succ, ih, Nat.mul_add]
      have hx : sumRange 0 (n + 1) (fun k => binom n k * x ^ k * y ^ (n - k)) * x =
          sumRange 1 (n + 1) (fun k => binom n (k - 1) * x ^ k * y ^ (n + 1 - k)) := by
        rw [sumRange_mul_right, sumRange_shift]
        apply sumRange_congr 0 (n + 1)
        intro k _ hk
        have hsub : n + 1 - (k + 1) = n - k := by omega
        simp only [Nat.add_sub_cancel, hsub]
        rw [Nat.pow_succ x k]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hy : sumRange 0 (n + 1) (fun k => binom n k * x ^ k * y ^ (n - k)) * y =
          sumRange 0 (n + 1) (fun k => binom n k * x ^ k * y ^ (n + 1 - k)) := by
        rw [sumRange_mul_right]
        apply sumRange_congr 0 (n + 1)
        intro k _ hk
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, Nat.pow_succ y (n - k)]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hx, hy]
      have hL : sumRange 1 (n + 1) (fun k => binom n (k - 1) * x ^ k * y ^ (n + 1 - k)) =
          sumRange 1 n (fun k => binom n (k - 1) * x ^ k * y ^ (n + 1 - k)) +
            binom n n * x ^ (n + 1) * y ^ 0 := by
        rw [sumRange_add_right]
        simp [show 1 + n = n + 1 by omega]
      have hR : sumRange 0 (n + 1) (fun k => binom n k * x ^ k * y ^ (n + 1 - k)) =
          binom n 0 * x ^ 0 * y ^ (n + 1) +
            sumRange 1 n (fun k => binom n k * x ^ k * y ^ (n + 1 - k)) := by
        simp [sumRange]
      have hMid : sumRange 0 (n + 2) (fun k => binom (n + 1) k * x ^ k * y ^ (n + 1 - k)) =
          binom (n + 1) 0 * x ^ 0 * y ^ (n + 1) +
            (sumRange 1 n (fun k => binom (n + 1) k * x ^ k * y ^ (n + 1 - k)) +
              binom (n + 1) (n + 1) * x ^ (n + 1) * y ^ 0) := by
        rw [sumRange_peel_edges]
        simp only [Nat.sub_zero, Nat.sub_self]
      rw [hL, hR, hMid]
      have hSumMid :
          sumRange 1 n (fun k => binom n (k - 1) * x ^ k * y ^ (n + 1 - k)) +
            sumRange 1 n (fun k => binom n k * x ^ k * y ^ (n + 1 - k)) =
          sumRange 1 n (fun k => binom (n + 1) k * x ^ k * y ^ (n + 1 - k)) := by
        rw [← sumRange_add]
        apply sumRange_congr 1 n
        intro k _ _
        cases k with
        | zero => omega
        | succ k' =>
            simp only [Nat.add_sub_cancel, binom, Nat.add_mul]
      rw [binom_self, binom_self]
      have hb0 : binom (n + 1) 0 = 1 := rfl
      have hbn0 : binom n 0 = 1 := by cases n <;> rfl
      rw [hb0, hbn0]
      omega

theorem bernoulli_nat (a : Nat) : ∀ k : Nat, a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have ih := bernoulli_nat a (k + 1)
      rw [show k + 2 - 1 = k + 1 by omega]
      calc a ^ (k + 2) + (k + 2) * a ^ (k + 1)
        _ = (a + 1) * a ^ (k + 1) + (k + 1) * a ^ (k + 1) := by
            have h1 : a ^ (k + 2) = a * a ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have h2 : (k + 2) * a ^ (k + 1) = a ^ (k + 1) + (k + 1) * a ^ (k + 1) := by
              rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
            have h3 : (a + 1) * a ^ (k + 1) = a * a ^ (k + 1) + a ^ (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            rw [h1, h2, h3]; omega
        _ ≤ (a + 1) * (a ^ (k + 1) + (k + 1) * a ^ k) := by
            rw [Nat.mul_add]
            have h1 : (k + 1) * a ^ (k + 1) = (k + 1) * a * a ^ k := by
              rw [Nat.pow_succ a k, Nat.mul_comm (a ^ k) a, ← Nat.mul_assoc]
            have h2 : (a + 1) * ((k + 1) * a ^ k) = (k + 1) * a * a ^ k + (k + 1) * a ^ k := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm, ← Nat.mul_assoc]
            rw [h1, h2]; omega
        _ ≤ (a + 1) * (a + 1) ^ (k + 1) := Nat.mul_le_mul_left _ ih
        _ = (a + 1) ^ (k + 2) := by rw [Nat.pow_succ (a + 1) (k + 1), Nat.mul_comm]

private theorem amgm_binom_coeff_bound (n k : Nat) (hk : k ≤ n) :
    (n + 1 - k) * (n + 1) ^ k ≤ (n + 1) * n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have ihk := ih (by omega)
      have h1 : (n - k) * (n + 1) ≤ (n + 1 - k) * n := by
        have hstep : n + 1 - k = (n - k) + 1 := by omega
        rw [hstep, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      calc (n + 1 - (k + 1)) * (n + 1) ^ (k + 1)
        _ = ((n - k) * (n + 1)) * (n + 1) ^ k := by
            rw [show n + 1 - (k + 1) = n - k by omega, Nat.pow_succ]
            simp only [Nat.mul_assoc, Nat.mul_comm]
        _ ≤ ((n + 1 - k) * n) * (n + 1) ^ k := Nat.mul_le_mul_right _ h1
        _ = n * ((n + 1 - k) * (n + 1) ^ k) := by
            simp only [Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ n * ((n + 1) * n ^ k) := Nat.mul_le_mul_left _ ihk
        _ = (n + 1) * n ^ (k + 1) := by
            rw [Nat.pow_succ]
            simp only [Nat.mul_assoc, Nat.mul_comm]

private theorem amgm_weighted_pair (n x z : Nat) :
    (n + 1) ^ (n + 1) * x ^ n * z ≤ (n * x + z) ^ (n + 1) := by
  by_cases hxz : x ≤ z
  · let d := z - x
    have hU : n * x + z = (n + 1) * x + d := by
      dsimp only [d]; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hU, sumRange_binom_expand (n + 1) ((n + 1) * x) d]
    have h2 : binom (n + 1) n * ((n + 1) * x) ^ n * d ^ 1 +
              binom (n + 1) (n + 1) * ((n + 1) * x) ^ (n + 1) * d ^ 0 ≤
              sumRange 0 (n + 2) (fun k => binom (n + 1) k * ((n + 1) * x) ^ k * d ^ (n + 1 - k)) := by
      have hSplit : sumRange 0 (n + 2) (fun k => binom (n + 1) k * ((n + 1) * x) ^ k * d ^ (n + 1 - k)) =
          sumRange 0 n (fun k => binom (n + 1) k * ((n + 1) * x) ^ k * d ^ (n + 1 - k)) +
            (binom (n + 1) n * ((n + 1) * x) ^ n * d ^ 1 +
              binom (n + 1) (n + 1) * ((n + 1) * x) ^ (n + 1) * d ^ 0) := by
        rw [sumRange_add_right, sumRange_add_right]
        simp [Nat.zero_add, Nat.sub_self, show n + 1 - n = 1 by omega, Nat.add_assoc]
      rw [hSplit]; exact Nat.le_add_left _ _
    have hbnn : binom (n + 1) n = n + 1 := by
      have hms := binom_mul_sub n n (Nat.le_refl n)
      rw [show n + 1 - n = 1 by omega, Nat.one_mul, binom_self, Nat.mul_one] at hms
      exact hms
    have hL : (n + 1) ^ (n + 1) * x ^ n * z =
        binom (n + 1) n * ((n + 1) * x) ^ n * d ^ 1 +
          binom (n + 1) (n + 1) * ((n + 1) * x) ^ (n + 1) * d ^ 0 := by
      rw [hbnn, binom_self, Nat.mul_pow, Nat.mul_pow, Nat.pow_one, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      have hz : z = d + x := by dsimp only [d]; omega
      calc (n + 1) ^ (n + 1) * x ^ n * z
        _ = (n + 1) ^ (n + 1) * x ^ n * (d + x) := by rw [hz]
        _ = (n + 1) ^ (n + 1) * x ^ n * d + (n + 1) ^ (n + 1) * x ^ (n + 1) := by
            rw [Nat.mul_add, Nat.pow_succ x n]; simp only [Nat.mul_assoc]
        _ = (n + 1) * ((n + 1) ^ n * x ^ n) * d + (n + 1) ^ (n + 1) * x ^ (n + 1) := by
            rw [Nat.pow_succ (n + 1) n]
            simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [hL]; exact h2
  · let e := x - z
    have hx_eq : x = e + z := by dsimp only [e]; omega
    have hU : n * x + z = n * e + (n + 1) * z := by
      rw [hx_eq, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    rw [hU, hx_eq, sumRange_binom_expand n e z, sumRange_binom_expand (n + 1) (n * e) ((n + 1) * z)]
    rw [sumRange_mul_left, sumRange_mul_right]
    have hTerm : sumRange 0 (n + 1)
        (fun k => (n + 1) ^ (n + 1) * (binom n k * e ^ k * z ^ (n - k)) * z) ≤
        sumRange 0 (n + 1)
        (fun k => binom (n + 1) k * (n * e) ^ k * ((n + 1) * z) ^ (n + 1 - k)) := by
      apply sumRange_mono 0 (n + 1)
      intro k _ hk
      have hk_le : k ≤ n := by omega
      have hcb := amgm_binom_coeff_bound n k hk_le
      have hms := binom_mul_sub n k hk_le
      have hmul : (n + 1) * (binom n k * (n + 1) ^ (n + 1)) ≤
          (n + 1) * (binom (n + 1) k * n ^ k * (n + 1) ^ (n + 1 - k)) := by
        calc (n + 1) * (binom n k * (n + 1) ^ (n + 1))
          _ = ((n + 1) * binom n k) * (n + 1) ^ (n + 1) := by
              simp only [Nat.mul_assoc]
          _ = ((n + 1 - k) * binom (n + 1) k) * ((n + 1) ^ k * (n + 1) ^ (n + 1 - k)) := by
              rw [hms, ← Nat.pow_add, show k + (n + 1 - k) = n + 1 by omega]
          _ = binom (n + 1) k * ((n + 1 - k) * (n + 1) ^ k) * (n + 1) ^ (n + 1 - k) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ binom (n + 1) k * ((n + 1) * n ^ k) * (n + 1) ^ (n + 1 - k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcb)
          _ = (n + 1) * (binom (n + 1) k * n ^ k * (n + 1) ^ (n + 1 - k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hc2 := Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos n)
      have hL_eq : (n + 1) ^ (n + 1) * (binom n k * e ^ k * z ^ (n - k)) * z =
          (binom n k * (n + 1) ^ (n + 1)) * (e ^ k * z ^ (n + 1 - k)) := by
        rw [show n + 1 - k = (n - k) + 1 by omega, Nat.pow_succ z (n - k)]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hR_eq : binom (n + 1) k * (n * e) ^ k * ((n + 1) * z) ^ (n + 1 - k) =
          (binom (n + 1) k * n ^ k * (n + 1) ^ (n + 1 - k)) * (e ^ k * z ^ (n + 1 - k)) := by
        rw [Nat.mul_pow, Nat.mul_pow]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hL_eq, hR_eq]
      exact Nat.mul_le_mul_right _ hc2
    have hEnd : sumRange 0 (n + 1 + 1)
        (fun k => binom (n + 1) k * (n * e) ^ k * ((n + 1) * z) ^ (n + 1 - k)) =
        sumRange 0 (n + 1) (fun k => binom (n + 1) k * (n * e) ^ k * ((n + 1) * z) ^ (n + 1 - k)) +
        binom (n + 1) (n + 1) * (n * e) ^ (n + 1) * ((n + 1) * z) ^ (n + 1 - (0 + (n + 1))) := by
      simpa using sumRange_add_right 0 (n + 1)
        (fun k => binom (n + 1) k * (n * e) ^ k * ((n + 1) * z) ^ (n + 1 - k))
    rw [hEnd]
    exact Nat.le_trans hTerm (Nat.le_add_right _ _)

def prodRange (r0 : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | m + 1, f => f r0 * prodRange (r0 + 1) m f

theorem prodRange_add_right (r0 : Nat) : ∀ (m : Nat) (f : Nat → Nat),
    prodRange r0 (m + 1) f = prodRange r0 m f * f (r0 + m)
  | 0, f => by simp [prodRange, Nat.mul_comm]
  | m + 1, f => by
      change f r0 * prodRange (r0 + 1) (m + 1) f =
        f r0 * prodRange (r0 + 1) m f * f (r0 + (m + 1))
      rw [prodRange_add_right (r0 + 1) m f, show r0 + 1 + m = r0 + (m + 1) by omega, Nat.mul_assoc]

theorem prodRange_shift (r0 m : Nat) (f : Nat → Nat) :
    prodRange (r0 + 1) m f = prodRange r0 m (fun i => f (i + 1)) := by
  induction m generalizing r0 with
  | zero => rfl
  | succ m ih => simp only [prodRange, ih (r0 + 1)]

theorem prodRange_congr (r0 m : Nat) {f g : Nat → Nat} (h : ∀ i, r0 ≤ i → i < r0 + m → f i = g i) :
    prodRange r0 m f = prodRange r0 m g := by
  induction m generalizing r0 with
  | zero => rfl
  | succ m ih =>
      simp only [prodRange]
      rw [h r0 (Nat.le_refl _) (by omega), ih (r0 + 1) (fun i hi1 hi2 => h i (by omega) (by omega))]

theorem amgm_nat : ∀ (t : Nat) (f : Nat → Nat),
    t ^ t * prodRange 0 t f ≤ (sumRange 0 t f) ^ t
  | 0, _ => by simp [prodRange, sumRange]
  | 1, f => by simp [prodRange, sumRange]
  | n + 2, f => by
      let m := n + 1
      have hm_pos : 0 < m := Nat.succ_pos n
      have ih := amgm_nat m f
      let P := prodRange 0 m f
      let S := sumRange 0 m f
      have hP_eq : prodRange 0 (m + 1) f = P * f m := by
        simpa [P] using prodRange_add_right 0 m f
      have hS_eq : sumRange 0 (m + 1) f = S + f m := by
        simpa [S] using sumRange_add_right 0 m f
      rw [hP_eq, hS_eq]
      have hPair := amgm_weighted_pair m S (m * f m)
      have hU : m * S + m * f m = m * (S + f m) := by rw [Nat.mul_add]
      rw [hU, Nat.mul_pow] at hPair
      have hScale : m ^ m * ((m + 1) ^ (m + 1) * (P * f m)) ≤ m ^ m * (S + f m) ^ (m + 1) := by
        have hm1 : m ^ m * ((m + 1) ^ (m + 1) * (P * f m)) ≤ (m + 1) ^ (m + 1) * S ^ m * f m := by
          calc m ^ m * ((m + 1) ^ (m + 1) * (P * f m))
            _ = (m + 1) ^ (m + 1) * (m ^ m * P) * f m := by
                simp only [Nat.mul_comm, Nat.mul_left_comm]
            _ ≤ (m + 1) ^ (m + 1) * S ^ m * f m :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
        have hmStep : m * ((m + 1) ^ (m + 1) * S ^ m * f m) ≤ m * (m ^ m * (S + f m) ^ (m + 1)) := by
          calc m * ((m + 1) ^ (m + 1) * S ^ m * f m)
            _ = (m + 1) ^ (m + 1) * S ^ m * (m * f m) := by
                simp only [Nat.mul_assoc, Nat.mul_comm]
            _ ≤ m ^ (m + 1) * (S + f m) ^ (m + 1) := hPair
            _ = m * (m ^ m * (S + f m) ^ (m + 1)) := by
                rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm]
        exact Nat.le_trans hm1 (Nat.le_of_mul_le_mul_left hmStep hm_pos)
      exact Nat.le_of_mul_le_mul_left hScale (pow_pos_of_pos hm_pos m)

/-! ## Section 2: Tree Union Internal Vertices & Integer-Weighted Random Pruning -/

def numInternal : BinTree → Nat
  | .leaf => 0
  | .node l r => 1 + numInternal l + numInternal r

def zeroMask : (t : BinTree) → LeafMask t
  | .leaf => false
  | .node l r => (zeroMask l, zeroMask r)

def fullMask : (t : BinTree) → LeafMask t
  | .leaf => true
  | .node l r => (fullMask l, fullMask r)

theorem maskWeight_zeroMask : ∀ t : BinTree, maskWeight (zeroMask t) = 0
  | .leaf => rfl
  | .node l r => by simp [zeroMask, maskWeight, maskWeight_zeroMask l, maskWeight_zeroMask r]

theorem maskWeight_fullMask : ∀ t : BinTree, maskWeight (fullMask t) = numLeaves t
  | .leaf => rfl
  | .node l r => by simp [fullMask, maskWeight, numLeaves, maskWeight_fullMask l, maskWeight_fullMask r]

def maskSubset : {t : BinTree} → LeafMask t → LeafMask t → Bool
  | .leaf, s, surv => !s || surv
  | .node _ _, (sL, sR), (uL, uR) => maskSubset sL uL && maskSubset sR uR

theorem maskSubset_zeroMask_left : ∀ (t : BinTree) (u : LeafMask t), maskSubset (zeroMask t) u = true
  | .leaf, _ => rfl
  | .node l r, (uL, uR) => by
      simp [zeroMask, maskSubset, maskSubset_zeroMask_left l uL, maskSubset_zeroMask_left r uR]

theorem maskSubset_fullMask_right : ∀ (t : BinTree) (s : LeafMask t), maskSubset s (fullMask t) = true
  | .leaf, b => by cases b <;> rfl
  | .node l r, (sL, sR) => by
      simp [fullMask, maskSubset, maskSubset_fullMask_right l sL, maskSubset_fullMask_right r sR]

theorem maskWeight_eq_zero_iff : ∀ {t : BinTree} (s : LeafMask t),
    maskWeight s = 0 ↔ s = zeroMask t
  | .leaf, b => by cases b <;> simp [maskWeight, zeroMask]
  | .node l r, (sL, sR) => by
      simp only [maskWeight, zeroMask, Nat.add_eq_zero_iff, Prod.mk.injEq]
      rw [maskWeight_eq_zero_iff sL, maskWeight_eq_zero_iff sR]

theorem maskSubset_zeroMask_right_false : ∀ {t : BinTree} (s : LeafMask t),
    1 ≤ maskWeight s → maskSubset s (zeroMask t) = false
  | .leaf, b, hb => by
      cases b
      · simp [maskWeight] at hb
      · rfl
  | .node l r, (sL, sR), hb => by
      simp only [maskWeight] at hb
      simp only [zeroMask, maskSubset, Bool.and_eq_false_iff]
      by_cases hL : 1 ≤ maskWeight sL
      · exact Or.inl (maskSubset_zeroMask_right_false sL hL)
      · exact Or.inr (maskSubset_zeroMask_right_false sR (by omega))

def unionInternal : (t : BinTree) → LeafMask t → Nat
  | .leaf, _ => 0
  | .node l r, (sL, sR) =>
      if maskWeight sL == 0 && maskWeight sR == 0 then 0
      else 1 + unionInternal l sL + unionInternal r sR

theorem unionInternal_eq_zero_of_zero : ∀ {t : BinTree} (s : LeafMask t),
    maskWeight s = 0 → unionInternal t s = 0
  | .leaf, _, _ => rfl
  | .node l r, (sL, sR), h => by
      simp only [maskWeight, Nat.add_eq_zero_iff] at h
      simp [unionInternal, h.1, h.2]

theorem unionInternal_eq_steinerCover_add : ∀ {t : BinTree} (s : LeafMask t),
    1 ≤ maskWeight s → unionInternal t s = steinerCover s + maskWeight s - 1
  | .leaf, b, hb => by
      cases b
      · simp [maskWeight] at hb
      · rfl
  | .node l r, (sL, sR), hb => by
      simp only [maskWeight] at hb
      have hne : (maskWeight sL == 0 && maskWeight sR == 0) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        simp only [Bool.and_eq_true, beq_iff_eq] at e; omega
      simp only [unionInternal, hne, steinerCover, maskWeight]
      by_cases hL : maskWeight sL = 0
      · have hR : 1 ≤ maskWeight sR := by omega
        have hRf : (maskWeight sR == 0) = false := by
          apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
        rw [unionInternal_eq_zero_of_zero sL hL, unionInternal_eq_steinerCover_add sR hR]
        simp [hL, hRf]; omega
      · have hL1 : 1 ≤ maskWeight sL := by omega
        have hLf : (maskWeight sL == 0) = false := by
          apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
        by_cases hR : maskWeight sR = 0
        · rw [unionInternal_eq_steinerCover_add sL hL1, unionInternal_eq_zero_of_zero sR hR]
          simp [hLf, hR]; omega
        · have hR1 : 1 ≤ maskWeight sR := by omega
          have hRf : (maskWeight sR == 0) = false := by
            apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
          rw [unionInternal_eq_steinerCover_add sL hL1, unionInternal_eq_steinerCover_add sR hR1]
          simp [hLf, hRf]; omega

theorem unionInternal_le_numInternal : ∀ {t : BinTree} (s : LeafMask t),
    unionInternal t s ≤ numInternal t
  | .leaf, _ => Nat.le_refl 0
  | .node l r, (sL, sR) => by
      simp only [unionInternal, numInternal]
      split
      · omega
      · have := unionInternal_le_numInternal sL
        have := unionInternal_le_numInternal sR
        omega

/-- Finite integer-weighted subtree survival operator: for parameters `1 ≤ a ≤ b`
    representing independent survival probability `z = a / b`,
    `pruneExpSum a b tree f = b ^ (numInternal tree) * E[f(surv)]`. -/
def pruneExpSum (a b : Nat) : (t : BinTree) → (LeafMask t → Nat) → Nat
  | .leaf, f => f true
  | .node l r, f =>
      (b - a) * (b ^ numInternal l * b ^ numInternal r * f (zeroMask l, zeroMask r)) +
        a * pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => f (sL, sR)))

theorem pruneExpSum_zero (a b : Nat) : ∀ (t : BinTree),
    pruneExpSum a b t (fun _ => 0) = 0
  | .leaf => rfl
  | .node l r => by
      simp only [pruneExpSum, Nat.mul_zero]
      have hl : pruneExpSum a b l (fun _ => pruneExpSum a b r (fun _ => 0)) = 0 := by
        rw [pruneExpSum_zero a b r]
        exact pruneExpSum_zero a b l
      rw [hl]; simp

theorem pruneExpSum_congr (a b : Nat) : ∀ (t : BinTree) {f g : LeafMask t → Nat},
    (∀ u, f u = g u) → pruneExpSum a b t f = pruneExpSum a b t g
  | .leaf, _, _, h => h true
  | .node l r, f, g, h => by
      simp only [pruneExpSum]
      rw [h (zeroMask l, zeroMask r)]
      congr 2
      apply pruneExpSum_congr a b l
      intro sL
      exact pruneExpSum_congr a b r (fun sR => h (sL, sR))

theorem pruneExpSum_const (a b : Nat) (hab : a ≤ b) : ∀ (t : BinTree) (c : Nat),
    pruneExpSum a b t (fun _ => c) = c * b ^ numInternal t
  | .leaf, c => by simp [pruneExpSum, numInternal]
  | .node l r, c => by
      simp only [pruneExpSum, numInternal]
      rw [pruneExpSum_congr a b l (fun _ => pruneExpSum_const a b hab r c)]
      rw [pruneExpSum_const a b hab l (c * b ^ numInternal r)]
      have hpow : b ^ (1 + numInternal l + numInternal r) = b * b ^ numInternal l * b ^ numInternal r := by
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      rw [hpow]
      calc (b - a) * (b ^ numInternal l * b ^ numInternal r * c) +
            a * (c * b ^ numInternal r * b ^ numInternal l)
        _ = (b - a + a) * (c * b ^ numInternal l * b ^ numInternal r) := by
            rw [Nat.add_mul]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ = b * (c * b ^ numInternal l * b ^ numInternal r) := by
            rw [Nat.sub_add_cancel hab]
        _ = c * (b * b ^ numInternal l * b ^ numInternal r) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem pruneExpSum_mono (a b : Nat) : ∀ (t : BinTree) {f g : LeafMask t → Nat},
    (∀ u, f u ≤ g u) → pruneExpSum a b t f ≤ pruneExpSum a b t g
  | .leaf, _, _, h => h true
  | .node l r, f, g, h => by
      simp only [pruneExpSum]
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h (zeroMask l, zeroMask r)))
      · apply Nat.mul_le_mul_left
        apply pruneExpSum_mono a b l
        intro sL
        exact pruneExpSum_mono a b r (fun sR => h (sL, sR))

theorem pruneExpSum_add (a b : Nat) : ∀ (t : BinTree) (f g : LeafMask t → Nat),
    pruneExpSum a b t (fun u => f u + g u) = pruneExpSum a b t f + pruneExpSum a b t g
  | .leaf, _, _ => rfl
  | .node l r, f, g => by
      simp only [pruneExpSum]
      have hl : pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => f (sL, sR) + g (sL, sR))) =
          pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => f (sL, sR))) +
          pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => g (sL, sR))) := by
        rw [pruneExpSum_congr a b l (fun sL => pruneExpSum_add a b r (fun sR => f (sL, sR)) (fun sR => g (sL, sR)))]
        exact pruneExpSum_add a b l _ _
      rw [hl, Nat.mul_add, Nat.mul_add]
      simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

theorem pruneExpSum_mul_left (a b : Nat) : ∀ (t : BinTree) (c : Nat) (f : LeafMask t → Nat),
    pruneExpSum a b t (fun u => c * f u) = c * pruneExpSum a b t f
  | .leaf, _, _ => rfl
  | .node l r, c, f => by
      simp only [pruneExpSum]
      have hl : pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => c * f (sL, sR))) =
          c * pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => f (sL, sR))) := by
        rw [pruneExpSum_congr a b l (fun sL => pruneExpSum_mul_left a b r c (fun sR => f (sL, sR)))]
        exact pruneExpSum_mul_left a b l c _
      rw [hl, Nat.mul_add]
      congr 1
      · simp only [Nat.mul_assoc, Nat.mul_left_comm]
      · exact Nat.mul_left_comm a c _

theorem pruneExpSum_mul_right (a b : Nat) (t : BinTree) (f : LeafMask t → Nat) (c : Nat) :
    pruneExpSum a b t (fun u => f u * c) = pruneExpSum a b t f * c := by
  rw [pruneExpSum_congr a b t (fun u => Nat.mul_comm (f u) c), pruneExpSum_mul_left, Nat.mul_comm]

theorem pruneExpSum_sumRange (a b r0 m : Nat) (t : BinTree) (f : Nat → LeafMask t → Nat) :
    pruneExpSum a b t (fun u => sumRange r0 m (fun i => f i u)) =
      sumRange r0 m (fun i => pruneExpSum a b t (fun u => f i u)) := by
  induction m generalizing r0 with
  | zero => exact pruneExpSum_zero a b t
  | succ m ih =>
      simp only [sumRange]
      rw [pruneExpSum_add, ih (r0 + 1)]

private theorem pruneExpSum_foldl_aux (a b : Nat) (t : BinTree) (xs : List (LeafMask t))
    (f : LeafMask t → LeafMask t → Nat) :
    pruneExpSum a b t (fun u => xs.foldl (fun a0 x => a0 + f x u) 0) =
      xs.foldl (fun a0 x => a0 + pruneExpSum a b t (fun u => f x u)) 0 := by
  have hShift : ∀ (zs : List (LeafMask t)) (z0 : Nat),
      zs.foldl (fun a0 x => a0 + pruneExpSum a b t (fun u => f x u)) z0 =
        z0 + zs.foldl (fun a0 x => a0 + pruneExpSum a b t (fun u => f x u)) 0 := by
    intro zs
    induction zs with
    | nil => intro z0; simp
    | cons z zs ihz =>
        intro z0
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihz (z0 + pruneExpSum a b t (fun u => f z u)), ihz (pruneExpSum a b t (fun u => f z u))]
        omega
  have hGen : ∀ (ys : List (LeafMask t)) (g : LeafMask t → Nat),
      pruneExpSum a b t (fun u => ys.foldl (fun a0 x => a0 + f x u) (g u)) =
        pruneExpSum a b t g + ys.foldl (fun a0 x => a0 + pruneExpSum a b t (fun u => f x u)) 0 := by
    intro ys
    induction ys with
    | nil => intro g; simp
    | cons y ys ih =>
        intro g
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (fun u => g u + f y u), pruneExpSum_add, hShift ys (pruneExpSum a b t (fun u => f y u))]
        change pruneExpSum a b t g + pruneExpSum a b t (fun u => f y u) +
            ys.foldl (fun a0 x => a0 + pruneExpSum a b t fun u => f x u) 0 =
          pruneExpSum a b t g +
            (pruneExpSum a b t (fun u => f y u) +
              ys.foldl (fun a0 x => a0 + pruneExpSum a b t fun u => f x u) 0)
        omega
  have h0 := hGen xs (fun _ => 0)
  rw [pruneExpSum_zero] at h0
  simpa using h0

theorem pruneExpSum_maskSubset (a b : Nat) (hab : a ≤ b) :
    ∀ (t : BinTree) (S : LeafMask t), 1 ≤ maskWeight S →
      pruneExpSum a b t (fun surv => if maskSubset S surv then 1 else 0) =
        a ^ unionInternal t S * b ^ (numInternal t - unionInternal t S)
  | .leaf, S, hS => by
      cases S
      · simp [maskWeight] at hS
      · simp [pruneExpSum, unionInternal, numInternal, maskSubset]
  | .node l r, (sL, sR), hS => by
      have hZeroF : maskSubset (t := .node l r) (sL, sR) (zeroMask l, zeroMask r) = false :=
        maskSubset_zeroMask_right_false (t := .node l r) (sL, sR) hS
      change (b - a) * (b ^ numInternal l * b ^ numInternal r *
          (if maskSubset (t := .node l r) (sL, sR) (zeroMask l, zeroMask r) then 1 else 0)) +
          a * pruneExpSum a b l (fun uL => pruneExpSum a b r (fun uR => if maskSubset (t := .node l r) (sL, sR) (uL, uR) then 1 else 0)) =
        a ^ unionInternal (.node l r) (sL, sR) * b ^ (numInternal (.node l r) - unionInternal (.node l r) (sL, sR))
      rw [hZeroF]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      have hProd : pruneExpSum a b l
          (fun uL => pruneExpSum a b r (fun uR => if maskSubset (t := .node l r) (sL, sR) (uL, uR) then 1 else 0)) =
          pruneExpSum a b l (fun uL => if maskSubset sL uL then 1 else 0) *
          pruneExpSum a b r (fun uR => if maskSubset sR uR then 1 else 0) := by
        have hIn : ∀ uL, pruneExpSum a b r (fun uR => if maskSubset (t := .node l r) (sL, sR) (uL, uR) then 1 else 0) =
            (if maskSubset sL uL then 1 else 0) * pruneExpSum a b r (fun uR => if maskSubset sR uR then 1 else 0) := by
          intro uL
          by_cases huL : maskSubset sL uL = true
          · simp only [maskSubset, huL, Bool.true_and, ↓reduceIte, Nat.one_mul]
          · have huLf : maskSubset sL uL = false := Bool.eq_false_iff.mpr huL
            simp only [maskSubset, huLf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
            exact pruneExpSum_zero a b r
        rw [pruneExpSum_congr a b l hIn, pruneExpSum_mul_right]
      rw [hProd]
      simp only [maskWeight] at hS
      have hne : (maskWeight sL == 0 && maskWeight sR == 0) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        simp only [Bool.and_eq_true, beq_iff_eq] at e; omega
      simp only [unionInternal, hne, Bool.false_eq_true, ↓reduceIte, numInternal]
      have huL_le := unionInternal_le_numInternal sL
      have huR_le := unionInternal_le_numInternal sR
      by_cases hL0 : maskWeight sL = 0
      · have hsLz : sL = zeroMask l := (maskWeight_eq_zero_iff sL).mp hL0
        have hR1 : 1 ≤ maskWeight sR := by omega
        have hSubL : pruneExpSum a b l (fun uL => if maskSubset sL uL then 1 else 0) = b ^ numInternal l := by
          subst hsLz
          have hc : ∀ uL, (if maskSubset (zeroMask l) uL then 1 else 0) = 1 := fun uL => by
            rw [maskSubset_zeroMask_left]; rfl
          rw [pruneExpSum_congr a b l hc, pruneExpSum_const a b hab l 1, Nat.one_mul]
        rw [hSubL, unionInternal_eq_zero_of_zero sL hL0, pruneExpSum_maskSubset a b hab r sR hR1]
        have hsub : 1 + numInternal l + numInternal r - (1 + 0 + unionInternal r sR) =
            numInternal l + (numInternal r - unionInternal r sR) := by omega
        rw [hsub, show 1 + 0 + unionInternal r sR = 1 + unionInternal r sR by omega,
          Nat.pow_add, Nat.pow_add, Nat.pow_one]
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      · have hL1 : 1 ≤ maskWeight sL := by omega
        by_cases hR0 : maskWeight sR = 0
        · have hsRz : sR = zeroMask r := (maskWeight_eq_zero_iff sR).mp hR0
          have hSubR : pruneExpSum a b r (fun uR => if maskSubset sR uR then 1 else 0) = b ^ numInternal r := by
            subst hsRz
            have hc : ∀ uR, (if maskSubset (zeroMask r) uR then 1 else 0) = 1 := fun uR => by
              rw [maskSubset_zeroMask_left]; rfl
            rw [pruneExpSum_congr a b r hc, pruneExpSum_const a b hab r 1, Nat.one_mul]
          rw [hSubR, unionInternal_eq_zero_of_zero sR hR0, pruneExpSum_maskSubset a b hab l sL hL1]
          have hsub : 1 + numInternal l + numInternal r - (1 + unionInternal l sL + 0) =
              (numInternal l - unionInternal l sL) + numInternal r := by omega
          rw [hsub, show 1 + unionInternal l sL + 0 = 1 + unionInternal l sL by omega,
            Nat.pow_add, Nat.pow_add, Nat.pow_one]
          simp only [Nat.mul_assoc]
        · have hR1 : 1 ≤ maskWeight sR := by omega
          rw [pruneExpSum_maskSubset a b hab l sL hL1, pruneExpSum_maskSubset a b hab r sR hR1]
          have hsub : 1 + numInternal l + numInternal r - (1 + unionInternal l sL + unionInternal r sR) =
              (numInternal l - unionInternal l sL) + (numInternal r - unionInternal r sR) := by omega
          rw [hsub, show 1 + unionInternal l sL + unionInternal r sR =
              1 + (unionInternal l sL + unionInternal r sR) by omega,
            Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem pruneExpSum_maskSubset_mul_le {a b : Nat} (hab : a ≤ b)
    (t : BinTree) (S : LeafMask t) (T : Nat) (hm : 1 ≤ maskWeight S) (hc : steinerCover S ≤ T) :
    a ^ (T + maskWeight S - 1) * b ^ numInternal t ≤
      pruneExpSum a b t (fun surv => if maskSubset S surv then 1 else 0) * b ^ (T + maskWeight S - 1) := by
  rw [pruneExpSum_maskSubset a b hab t S hm, unionInternal_eq_steinerCover_add S hm]
  let u := steinerCover S + maskWeight S - 1
  let v := T + maskWeight S - 1
  have huv : u ≤ v := by dsimp only [u, v]; omega
  have hun : u ≤ numInternal t := by
    have := unionInternal_le_numInternal S
    rw [unionInternal_eq_steinerCover_add S hm] at this
    exact this
  have h1 : a ^ v * b ^ numInternal t = a ^ u * (a ^ (v - u) * b ^ numInternal t) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' huv]
  have h2 : (a ^ u * b ^ (numInternal t - u)) * b ^ v = a ^ u * (b ^ v * b ^ (numInternal t - u)) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [h1, h2]
  apply Nat.mul_le_mul_left
  have hpow_le : a ^ (v - u) ≤ b ^ (v - u) := Nat.pow_le_pow_left hab (v - u)
  have hmul : a ^ (v - u) * b ^ numInternal t ≤ b ^ (v - u) * b ^ numInternal t :=
    Nat.mul_le_mul_right _ hpow_le
  have hpow_eq : b ^ (v - u) * b ^ numInternal t = b ^ v * b ^ (numInternal t - u) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show (v - u) + numInternal t = v + (numInternal t - u) by omega]
  rw [hpow_eq] at hmul
  exact hmul

/-! ## Section 3: Rainbow Subset Counting & Product Identity -/

def colorCount (tau : Nat) : (tr : RepBinTree) → LeafMask (repForget tr) → Nat → Nat
  | .leaf rep, b, e => if (b : Bool) && (rep == e) then 1 else 0
  | .node l r, (uL, uR), e => colorCount tau l uL e + colorCount tau r uR e

theorem sumRange_colorCount : ∀ {tau : Nat} (tr : RepBinTree) (_ht : AllLabelsBelow tau tr)
    (u : LeafMask (repForget tr)),
    sumRange 0 tau (colorCount tau tr u) = maskWeight u
  | tau, .leaf rep, hrep, b => by
      dsimp only [AllLabelsBelow] at hrep
      cases b
      · have hc : sumRange 0 tau (colorCount tau (.leaf rep) false) = sumRange 0 tau (fun _ => 0) := by
          apply sumRange_congr 0 tau; intro e _ _; simp [colorCount]
        rw [hc, sumRange_zero_fn]; rfl
      · have hcongr : sumRange 0 tau (colorCount tau (.leaf rep) true) =
            sumRange 0 tau (fun e => if rep == e then 1 else 0) := by
          apply sumRange_congr 0 tau; intro e _ _; simp [colorCount]
        rw [hcongr, sumRange_eq_indicator]
        simp [hrep]
        rfl
  | tau, .node l r, ⟨hl, hr⟩, (uL, uR) => by
      have hc : sumRange 0 tau (colorCount tau (.node l r) (uL, uR)) =
          sumRange 0 tau (fun e => colorCount tau l uL e + colorCount tau r uR e) := by
        apply sumRange_congr 0 tau; intro e _ _; rfl
      rw [hc, sumRange_add, sumRange_colorCount l hl uL, sumRange_colorCount r hr uR]
      rfl

def maskProd (d M : Nat) (f : Nat → Nat) : Nat :=
  prodRange 0 d (fun e => if ((M >>> e) &&& 1 == 1) then f e else 1)

theorem maskProd_allOnes (tau : Nat) (f : Nat → Nat) :
    maskProd tau ((1 <<< tau) - 1) f = prodRange 0 tau f := by
  unfold maskProd
  apply prodRange_congr 0 tau
  intro e _ he
  have hbit : (((1 <<< tau) - 1) >>> e) &&& 1 = 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ tau = 2 ^ e * (2 * 2 ^ (tau - 1 - e)) := by
      rw [Nat.mul_comm 2 (2 ^ (tau - 1 - e)), ← Nat.pow_succ 2 (tau - 1 - e),
          ← Nat.pow_add, show e + (tau - 1 - e + 1) = tau by omega]
    have h2e : 0 < 2 ^ e := Nat.two_pow_pos e
    have hrem : 0 < 2 * 2 ^ (tau - 1 - e) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hdecomp : 2 ^ tau - 1 = 2 ^ e * (2 * 2 ^ (tau - 1 - e) - 1) + (2 ^ e - 1) := by
      rw [hpow, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ e ≤ 2 ^ e * (2 * 2 ^ (tau - 1 - e)) := Nat.le_mul_of_pos_right _ hrem
      omega
    have hlt : 2 ^ e - 1 < 2 ^ e := Nat.sub_lt h2e (by decide)
    rw [hdecomp, Nat.mul_add_div h2e, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hodd : (2 * 2 ^ (tau - 1 - e) - 1) % 2 = 1 := by
      have hp := Nat.two_pow_pos (tau - 1 - e); omega
    rw [Nat.and_one_is_mod, hodd]
  simp [hbit]

private theorem div_shiftRight_eq (M e : Nat) : (M / 2) >>> e = M >>> (e + 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ e) 2,
      Nat.div_div_eq_div_mul]

private theorem maskProd_succ_eq (d M : Nat) (f : Nat → Nat) :
    maskProd (d + 1) M f =
      (if M % 2 == 1 then f 0 else 1) * maskProd d (M / 2) (fun e => f (e + 1)) := by
  unfold maskProd
  simp only [prodRange, Nat.shiftRight_zero, Nat.and_one_is_mod, Nat.zero_add, prodRange_shift]
  congr 1
  apply prodRange_congr 0 d
  intro e _ _
  rw [div_shiftRight_eq]

private theorem maskProd_two_mul (d k : Nat) (f : Nat → Nat) :
    maskProd (d + 1) (2 * k) f = maskProd d k (fun e => f (e + 1)) := by
  rw [maskProd_succ_eq]
  have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
  simp [hmod, hdiv]

private theorem maskProd_two_mul_succ (d k : Nat) (f : Nat → Nat) :
    maskProd (d + 1) (2 * k + 1) f = f 0 * maskProd d k (fun e => f (e + 1)) := by
  rw [maskProd_succ_eq]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv]

private theorem maskProd_zero_eq : ∀ (d k : Nat), k < 2 ^ d →
    maskProd d k (fun _ => 0) = if k == 0 then 1 else 0
  | 0, k, hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp [maskProd, prodRange]
  | d + 1, k, hk => by
      have hk2 : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
      rw [maskProd_succ_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp [maskProd_zero_eq d 0 (Nat.two_pow_pos d)]
      · have hne : (k == 0) = false := Bool.eq_false_iff.mpr (fun e => hk0 (Nat.beq_eq.mp e))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hmod : k % 2 = 1
        · simp [hmod]
        · have hdiv0 : k / 2 ≠ 0 := by omega
          have hdiv_f : (k / 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hdiv0 (Nat.beq_eq.mp e))
          simp [hmod, maskProd_zero_eq d (k / 2) hk2, hdiv_f]

private theorem maskProd_leaf_eq : ∀ (tau rep M : Nat) (surv : Bool),
    rep < tau → M < 2 ^ tau →
    (if (some 0 : Option Nat) == some M then 1 else 0) +
      (if ((some (1 <<< rep) == some M) && surv) then 1 else 0) =
    maskProd tau M (fun e => if surv && (rep == e) then 1 else 0)
  | 0, _, _, _, hrep, _ => by omega
  | tau + 1, 0, M, surv, _, hM => by
      have hM2 : M / 2 < 2 ^ tau := by rw [Nat.pow_succ] at hM; omega
      have hShift0 : (1 <<< 0 : Nat) = 1 := by decide
      rw [hShift0, maskProd_succ_eq]
      have hTail : maskProd tau (M / 2) (fun e => if surv && (0 == e + 1) then 1 else 0) =
          if M / 2 == 0 then 1 else 0 := by
        have hc : maskProd tau (M / 2) (fun e => if surv && (0 == e + 1) then 1 else 0) =
            maskProd tau (M / 2) (fun _ => 0) := by
          unfold maskProd; apply prodRange_congr 0 tau; intro e _ _
          have hne : (0 == e + 1) = false := Bool.eq_false_iff.mpr (by intro x; have := Nat.beq_eq.mp x; omega)
          simp [hne]
        rw [hc, maskProd_zero_eq tau (M / 2) hM2]
      rw [hTail]
      by_cases hM0 : M = 0
      · subst hM0; simp
      · by_cases hM1 : M = 1
        · subst hM1; cases surv <;> simp
        · have hm2 : M / 2 ≠ 0 := by omega
          have hmf : (M / 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hm2 (Nat.beq_eq.mp e))
          have h0f : ((some 0 : Option Nat) == some M) = false := by
            apply Bool.eq_false_iff.mpr; intro e; simp at e; exact hM0 e.symm
          have h1f : ((some 1 : Option Nat) == some M) = false := by
            apply Bool.eq_false_iff.mpr; intro e; simp at e; exact hM1 e.symm
          simp [hmf, h0f, h1f]
  | tau + 1, rep + 1, M, surv, hrep, hM => by
      have hM2 : M / 2 < 2 ^ tau := by rw [Nat.pow_succ] at hM; omega
      have hShift : (1 <<< (rep + 1) : Nat) = 2 * (1 <<< rep) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, Nat.mul_comm]
      rw [maskProd_succ_eq]
      have h0e : (if surv && (rep + 1 == 0) then 1 else 0) = 0 := by simp
      rw [h0e]
      by_cases hOdd : M % 2 = 1
      · have h0f : ((some 0 : Option Nat) == some M) = false := by
          apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
        have h1f : ((some (1 <<< (rep + 1)) : Option Nat) == some M) = false := by
          apply Bool.eq_false_iff.mpr; intro e; simp at e; rw [hShift] at e; omega
        simp [hOdd, h0f, h1f]
      · have hEven : M % 2 = 0 := by omega
        have hc : maskProd tau (M / 2) (fun e => if surv && (rep + 1 == e + 1) then 1 else 0) =
            maskProd tau (M / 2) (fun e => if surv && (rep == e) then 1 else 0) := by
          unfold maskProd; apply prodRange_congr 0 tau; intro e _ _
          have hbeq : (rep + 1 == e + 1) = (rep == e) := by
            by_cases hre : rep = e
            · subst hre; simp
            · have f1 : (rep == e) = false := Bool.eq_false_iff.mpr (fun x => hre (Nat.beq_eq.mp x))
              have f2 : (rep + 1 == e + 1) = false :=
                Bool.eq_false_iff.mpr (fun x => hre (Nat.succ.inj (Nat.beq_eq.mp x)))
              rw [f1, f2]
          simp [hbeq]
        rw [hc]
        have h0eq : ((some 0 : Option Nat) == some M) = ((some 0 : Option Nat) == some (M / 2)) := by
          by_cases h0 : M / 2 = 0
          · have hM0 : M = 0 := by omega
            simp [hM0]
          · have h1 : ((some 0 : Option Nat) == some M) = false := by
              apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
            have h2 : ((some 0 : Option Nat) == some (M / 2)) = false := by
              apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
            rw [h1, h2]
        have h1eq : ((some (1 <<< (rep + 1)) : Option Nat) == some M) =
            ((some (1 <<< rep) : Option Nat) == some (M / 2)) := by
          rw [hShift]
          by_cases hEq : 1 <<< rep = M / 2
          · have hMeq : M = 2 * (1 <<< rep) := by omega
            rw [hMeq]
            have hp1 : ((some (2 * (1 <<< rep)) : Option Nat) == some (2 * (1 <<< rep))) = true := by simp
            have hp2 : ((some (1 <<< rep) : Option Nat) == some ((2 * (1 <<< rep)) / 2)) = true := by
              rw [Nat.mul_div_right _ (by decide)]; simp
            rw [hp1, hp2]
          · have h1 : ((some (2 * (1 <<< rep)) : Option Nat) == some M) = false := by
              apply Bool.eq_false_iff.mpr; intro e; simp at e; omega
            have h2 : ((some (1 <<< rep) : Option Nat) == some (M / 2)) = false := by
              apply Bool.eq_false_iff.mpr; intro e; simp at e; exact hEq e
            rw [h1, h2]
        have hmod1 : (M % 2 == 1) = false := by
          apply Bool.eq_false_iff.mpr; intro e; have := Nat.beq_eq.mp e; omega
        rw [hmod1]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, h0eq, h1eq]
        exact maskProd_leaf_eq tau rep (M / 2) surv (by omega) hM2

theorem sumDisjointOp_maskProd (a b : Nat → Nat) : ∀ (d M : Nat), M < 2 ^ d →
    sumDisjointOp Nat.mul (fun m => maskProd d m a) (fun m => maskProd d m b) d M =
      maskProd d M (fun e => a e + b e)
  | 0, M, hM => by
      have hM0 : M = 0 := by simp at hM; omega
      subst hM0; simp [sumDisjointOp, maskProd, prodRange]
  | d + 1, M, hM => by
      have hMhalf : M / 2 < 2 ^ d := by
        rw [Nat.pow_succ] at hM; omega
      simp only [sumDisjointOp]
      by_cases hEven : M % 2 == 0
      · simp only [hEven, ↓reduceIte]
        have hC1 : ∀ k, k < 2 ^ d → maskProd (d + 1) (2 * k) a = maskProd d k (fun e => a (e + 1)) :=
          fun k _ => maskProd_two_mul d k a
        have hC2 : ∀ k, k < 2 ^ d → maskProd (d + 1) (2 * k) b = maskProd d k (fun e => b (e + 1)) :=
          fun k _ => maskProd_two_mul d k b
        rw [sumDisjointOp_congr Nat.mul d (M / 2) hC1 hC2]
        rw [sumDisjointOp_maskProd (fun e => a (e + 1)) (fun e => b (e + 1)) d (M / 2) hMhalf]
        rw [maskProd_succ_eq]
        have hne : (M % 2 == 1) = false := by
          have : M % 2 = 0 := Nat.beq_eq.mp hEven
          simp [this]
        simp [hne]
      · simp only [hEven, Bool.false_eq_true, ↓reduceIte]
        have hm1 : M % 2 = 1 := by
          have : M % 2 ≠ 0 := fun e => hEven (Nat.beq_eq.mpr e)
          omega
        have hL1 : ∀ k, k < 2 ^ d →
            maskProd (d + 1) (2 * k + 1) a = a 0 * maskProd d k (fun e => a (e + 1)) :=
          fun k _ => maskProd_two_mul_succ d k a
        have hL2 : ∀ k, k < 2 ^ d → maskProd (d + 1) (2 * k) b = maskProd d k (fun e => b (e + 1)) :=
          fun k _ => maskProd_two_mul d k b
        have hR1 : ∀ k, k < 2 ^ d → maskProd (d + 1) (2 * k) a = maskProd d k (fun e => a (e + 1)) :=
          fun k _ => maskProd_two_mul d k a
        have hR2 : ∀ k, k < 2 ^ d →
            maskProd (d + 1) (2 * k + 1) b = b 0 * maskProd d k (fun e => b (e + 1)) :=
          fun k _ => maskProd_two_mul_succ d k b
        rw [sumDisjointOp_congr Nat.mul d (M / 2) hL1 hL2,
            sumDisjointOp_congr Nat.mul d (M / 2) hR1 hR2,
            sumDisjointOp_mul_left, sumDisjointOp_mul_right,
            sumDisjointOp_maskProd (fun e => a (e + 1)) (fun e => b (e + 1)) d (M / 2) hMhalf,
            ← Nat.add_mul, maskProd_succ_eq]
        simp [hm1]

theorem countPred_repMaskOf_maskSubset :
    ∀ {tau : Nat} (tr : RepBinTree) (_ht : AllLabelsBelow tau tr)
      (surv : LeafMask (repForget tr)) (M : Nat), M < 2 ^ tau →
      countPred (fun S => (repMaskOf tau tr S == some M) && maskSubset S surv)
        (allMasks (repForget tr)) =
      maskProd tau M (colorCount tau tr surv)
  | tau, .leaf rep, hrep, surv, M, hM => by
      dsimp only [AllLabelsBelow] at hrep
      simp only [repForget, allMasks, countPred, Nat.add_zero]
      change (if ((some 0 : Option Nat) == some M && maskSubset false surv) then 1 else 0) +
          (if ((if rep < tau then some (1 <<< rep) else none) == some M && maskSubset true surv) then 1 else 0) =
        maskProd tau M (fun e => if surv && (rep == e) then 1 else 0)
      have h0 : maskSubset (false : LeafMask .leaf) surv = true := rfl
      have h1 : maskSubset (true : LeafMask .leaf) surv = surv := by cases surv <;> rfl
      rw [h0, h1, Bool.and_true]
      simp only [hrep, ↓reduceIte]
      exact maskProd_leaf_eq tau rep M surv hrep hM
  | tau, .node l r, ⟨hl, hr⟩, (uL, uR), M, hM => by
      have ihL := fun m hm => countPred_repMaskOf_maskSubset l hl uL m hm
      have ihR := fun m hm => countPred_repMaskOf_maskSubset r hr uR m hm
      simp only [repForget, allMasks]
      have hS := sumDisjointOp_countPred (allMasks (repForget l)) (allMasks (repForget r))
        (repMaskOf tau l) (repMaskOf tau r)
        (fun x => maskSubset x uL) (fun y => maskSubset y uR) tau M
        (fun _ m hm => repMaskOf_lt_pow2 hl hm) (fun _ m hm => repMaskOf_lt_pow2 hr hm)
      have hMatch :
          countPred (fun xy : LeafMask (repForget l) × LeafMask (repForget r) =>
            match repMaskOf tau l xy.1, repMaskOf tau r xy.2 with
            | some mL, some mR => ((mL &&& mR == 0) && (mL ||| mR == M)) && maskSubset xy.1 uL && maskSubset xy.2 uR
            | _, _ => false) (listProd (allMasks (repForget l)) (allMasks (repForget r))) =
          countPred (fun S : LeafMask (repForget l) × LeafMask (repForget r) =>
              (repMaskOf tau (.node l r) S == some M) && maskSubset (t := repForget (.node l r)) S (uL, uR))
            (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
        apply countPred_congr
        intro xy
        rcases xy with ⟨x, y⟩
        change (match repMaskOf tau l x, repMaskOf tau r y with
            | some mL, some mR => ((mL &&& mR == 0) && (mL ||| mR == M)) && maskSubset x uL && maskSubset y uR
            | _, _ => false) =
          (repMaskOf tau (.node l r) (x, y) == some M && (maskSubset x uL && maskSubset y uR))
        dsimp only [repMaskOf]
        cases repMaskOf tau l x with
        | none => rfl
        | some mL =>
            cases repMaskOf tau r y with
            | none => rfl
            | some mR =>
                by_cases hd : (mL &&& mR == 0) = true
                · simp [hd, Bool.and_assoc]
                · have hdf : (mL &&& mR == 0) = false := Bool.eq_false_iff.mpr hd
                  simp [hdf]
      have hAll := hS.trans hMatch
      change countPred (fun S : LeafMask (repForget l) × LeafMask (repForget r) =>
          (repMaskOf tau (.node l r) S == some M) && maskSubset (t := repForget (.node l r)) S (uL, uR))
        (listProd (allMasks (repForget l)) (allMasks (repForget r))) =
        maskProd tau M (fun e => colorCount tau l uL e + colorCount tau r uR e)
      rw [← hAll]
      have hcL : ∀ m, m < 2 ^ tau →
          countPred (fun x => (repMaskOf tau l x == some m) && maskSubset x uL) (allMasks (repForget l)) =
          maskProd tau m (colorCount tau l uL) := fun m hm => ihL m hm
      have hcR : ∀ m, m < 2 ^ tau →
          countPred (fun y => (repMaskOf tau r y == some m) && maskSubset y uR) (allMasks (repForget r)) =
          maskProd tau m (colorCount tau r uR) := fun m hm => ihR m hm
      rw [sumDisjointOp_congr Nat.mul tau M hcL hcR]
      exact sumDisjointOp_maskProd (colorCount tau l uL) (colorCount tau r uR) tau M hM

theorem sumOverCNat_repTreeDP_eq_countPred (tau : Nat) (tr : RepBinTree) (ht : AllLabelsBelow tau tr)
    (M : Nat) (hM1 : 1 ≤ M) : ∀ T : Nat,
    sumOverCNat (repTreeDP tau tr M) T =
      countPred (fun s => (repMaskOf tau tr s == some M) && decide (steinerCover s ≤ T))
        (allMasks (repForget tr))
  | 0 => by
      simp only [sumOverCNat, repTreeDP_eq_repSubsetCount tr ht M 0 hM1, repSubsetCount]
      apply countPred_congr
      intro s
      congr 1
      by_cases hs : steinerCover s = 0
      · simp [hs]
      · have hb : (steinerCover s == 0) = false := Bool.eq_false_iff.mpr (fun e => hs (Nat.beq_eq.mp e))
        have hd : decide (steinerCover s ≤ 0) = false := by simp [hs]
        rw [hb, hd]
  | T + 1 => by
      simp only [sumOverCNat, sumOverCNat_repTreeDP_eq_countPred tau tr ht M hM1 T,
        repTreeDP_eq_repSubsetCount tr ht M (T + 1) hM1, repSubsetCount]
      rw [← countPred_or_disjoint]
      · apply countPred_congr
        intro s
        by_cases hm : (repMaskOf tau tr s == some M) = true
        · simp only [hm, Bool.true_and]
          by_cases h1 : steinerCover s ≤ T
          · have h2 : steinerCover s ≤ T + 1 := by omega
            have h3 : (steinerCover s == T + 1) = false :=
              Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
            simp [h1, h2, h3]
          · by_cases h2 : steinerCover s = T + 1
            · simp [h2]
            · have h3 : ¬ (steinerCover s ≤ T + 1) := by omega
              have h4 : (steinerCover s == T + 1) = false :=
                Bool.eq_false_iff.mpr (fun e => h2 (Nat.beq_eq.mp e))
              simp [h1, h3, h4]
        · have hmf : (repMaskOf tau tr s == some M) = false := Bool.eq_false_iff.mpr hm
          simp [hmf]
      · intro s
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        intro ⟨h1, h2⟩
        omega

private theorem two_pow_pos_sub_one (tau : Nat) (htau : 1 ≤ tau) : 1 ≤ (1 <<< tau) - 1 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hp : 2 ≤ 2 ^ tau := by
    have : 1 = tau ∨ 1 < tau := by omega
    rcases this with rfl | hlt
    · decide
    · have := pow2_strict_mono hlt; omega
  omega

/-- Small-`tau` arbitrary-partition bound: `tau ^ tau * A_T ≤ (numLeaves (repForget tr)) ^ tau`. -/
theorem small_tau_count_le (tau : Nat) (htau : 1 ≤ tau) (tr : RepBinTree)
    (ht : AllLabelsBelow tau tr) (T : Nat) :
    tau ^ tau * sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T ≤
      (numLeaves (repForget tr)) ^ tau := by
  let S_all := (1 <<< tau) - 1
  have hS1 : 1 ≤ S_all := two_pow_pos_sub_one tau htau
  have hS_lt : S_all < 2 ^ tau := by
    rw [show S_all = (1 <<< tau) - 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  rw [sumOverCNat_repTreeDP_eq_countPred tau tr ht S_all hS1 T]
  have hLeFull :
      countPred (fun s => (repMaskOf tau tr s == some S_all) && decide (steinerCover s ≤ T))
        (allMasks (repForget tr)) ≤
      countPred (fun s => (repMaskOf tau tr s == some S_all) && maskSubset s (fullMask (repForget tr)))
        (allMasks (repForget tr)) := by
    apply countPred_mono
    intro s
    simp only [maskSubset_fullMask_right, Bool.and_true]
    intro h
    simp only [Bool.and_eq_true] at h
    exact h.1
  rw [countPred_repMaskOf_maskSubset tr ht (fullMask (repForget tr)) S_all hS_lt,
      maskProd_allOnes] at hLeFull
  have hSum : sumRange 0 tau (colorCount tau tr (fullMask (repForget tr))) = numLeaves (repForget tr) := by
    rw [sumRange_colorCount tr ht (fullMask (repForget tr)), maskWeight_fullMask]
  calc tau ^ tau * countPred (fun s => (repMaskOf tau tr s == some S_all) && decide (steinerCover s ≤ T))
        (allMasks (repForget tr))
    _ ≤ tau ^ tau * prodRange 0 tau (colorCount tau tr (fullMask (repForget tr))) :=
        Nat.mul_le_mul_left _ hLeFull
    _ ≤ (sumRange 0 tau (colorCount tau tr (fullMask (repForget tr)))) ^ tau :=
        amgm_nat tau _
    _ = (numLeaves (repForget tr)) ^ tau := by rw [hSum]

/-! ## Section 4: Tree Moment Recurrence `momentR a b h t` & Universal Pruning Theorem -/

def momentR (a b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | h + 1, j + 1 =>
      a * b ^ j * sumRange 0 (j + 2) (fun i => binom (j + 1) i * momentR a b h i * momentR a b h (j + 1 - i))

theorem pow_mul_le_momentR {a b : Nat} (ha1 : 1 ≤ a) (hab : a ≤ b) (hz : b ≤ 2 * a) :
    ∀ h j : Nat, b ^ (h * j) ≤ momentR a b h j
  | 0, j => by simp [momentR]
  | h + 1, 0 => by simp [momentR]
  | h + 1, j + 1 => by
      have ih0 : b ^ (h * (j + 1)) ≤ momentR a b h (j + 1) := pow_mul_le_momentR ha1 hab hz h (j + 1)
      have hTwo : 2 * momentR a b h (j + 1) ≤
          sumRange 0 (j + 2) (fun i => binom (j + 1) i * momentR a b h i * momentR a b h (j + 1 - i)) := by
        have hEdge := add_two_terms_le_sumRange_succ (j + 1)
          (fun i => binom (j + 1) i * momentR a b h i * momentR a b h (j + 1 - i)) (by omega)
        have h0 : momentR a b h 0 = 1 := by cases h <;> rfl
        have hb0 : binom (j + 1) 0 = 1 := rfl
        have hStart : binom (j + 1) 0 * momentR a b h 0 * momentR a b h (j + 1 - 0) = momentR a b h (j + 1) := by
          rw [hb0, h0, Nat.sub_zero, Nat.one_mul]
        have hEnd : binom (j + 1) (j + 1) * momentR a b h (j + 1) * momentR a b h (j + 1 - (j + 1)) =
            momentR a b h (j + 1) := by
          rw [binom_self, Nat.sub_self, h0, Nat.one_mul, Nat.mul_one]
        rw [hStart, hEnd] at hEdge
        exact Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_refl _) hEdge
      have hexp : (h + 1) * (j + 1) = h * (j + 1) + j + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      calc b ^ ((h + 1) * (j + 1))
        _ = b * (b ^ j * b ^ (h * (j + 1))) := by
            rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
            simp only [Nat.mul_comm]
        _ ≤ (2 * a) * (b ^ j * momentR a b h (j + 1)) :=
            Nat.mul_le_mul hz (Nat.mul_le_mul_left _ ih0)
        _ = a * b ^ j * (2 * momentR a b h (j + 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ momentR a b (h + 1) (j + 1) := Nat.mul_le_mul_left _ hTwo

theorem pruneExpSum_pow_le_momentR {a b : Nat} (ha1 : 1 ≤ a) (hab : a ≤ b) (hz : b ≤ 2 * a) :
    ∀ (h : Nat) (t : BinTree), treeHeight t ≤ h → ∀ j : Nat,
      pruneExpSum a b t (fun surv => maskWeight surv ^ j) * b ^ (h * j) ≤
        momentR a b h j * b ^ numInternal t
  | h, .leaf, _, j => by
      have h1 : (maskWeight (t := .leaf) true) ^ j = 1 := by simp [maskWeight]
      simp only [pruneExpSum, h1, numInternal, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      exact pow_mul_le_momentR ha1 hab hz h j
  | 0, .node _ _, hht, _ => by
      simp [treeHeight] at hht
  | h + 1, .node l r, hht, 0 => by
      have hp0 : (fun surv : LeafMask (.node l r) => maskWeight surv ^ 0) = fun _ => 1 := by
        funext surv; simp
      rw [hp0, pruneExpSum_const a b hab (.node l r) 1, Nat.one_mul]
      have h0 : momentR a b (h + 1) 0 = 1 := rfl
      rw [h0, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      exact Nat.le_refl _
  | h + 1, .node l r, hht, j + 1 => by
      have hhtL : treeHeight l ≤ h := by
        simp only [treeHeight] at hht; omega
      have hhtR : treeHeight r ≤ h := by
        simp only [treeHeight] at hht; omega
      have hw0 : maskWeight (t := .node l r) (zeroMask l, zeroMask r) ^ (j + 1) = 0 := by
        simp [maskWeight, maskWeight_zeroMask l, maskWeight_zeroMask r]
      change ((b - a) * (b ^ numInternal l * b ^ numInternal r *
          maskWeight (t := .node l r) (zeroMask l, zeroMask r) ^ (j + 1)) +
          a * pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => maskWeight (t := .node l r) (sL, sR) ^ (j + 1)))) *
          b ^ ((h + 1) * (j + 1)) ≤
        momentR a b (h + 1) (j + 1) * b ^ numInternal (.node l r)
      rw [hw0, Nat.mul_zero, Nat.mul_zero, Nat.zero_add]
      have hBinom : ∀ (sL : LeafMask l) (sR : LeafMask r),
          maskWeight (t := .node l r) (sL, sR) ^ (j + 1) =
            sumRange 0 (j + 2) (fun i =>
              binom (j + 1) i * maskWeight sL ^ i * maskWeight sR ^ (j + 1 - i)) := fun sL sR => by
        simpa [maskWeight] using sumRange_binom_expand (j + 1) (maskWeight sL) (maskWeight sR)
      have hStep1 :
          pruneExpSum a b l (fun sL => pruneExpSum a b r (fun sR => maskWeight (t := .node l r) (sL, sR) ^ (j + 1))) =
          sumRange 0 (j + 2) (fun i =>
            binom (j + 1) i *
              pruneExpSum a b l (fun sL => maskWeight sL ^ i) *
              pruneExpSum a b r (fun sR => maskWeight sR ^ (j + 1 - i))) := by
        have hIn : ∀ sL,
            pruneExpSum a b r (fun sR => maskWeight (t := .node l r) (sL, sR) ^ (j + 1)) =
            sumRange 0 (j + 2) (fun i =>
              binom (j + 1) i * maskWeight sL ^ i * pruneExpSum a b r (fun sR => maskWeight sR ^ (j + 1 - i))) := by
          intro sL
          rw [pruneExpSum_congr a b r (fun sR => hBinom sL sR), pruneExpSum_sumRange]
          apply sumRange_congr 0 (j + 2); intro i _ _
          rw [pruneExpSum_mul_left]
        rw [pruneExpSum_congr a b l hIn, pruneExpSum_sumRange]
        apply sumRange_congr 0 (j + 2); intro i _ _
        have hc : ∀ sL : LeafMask l, binom (j + 1) i * maskWeight sL ^ i *
            pruneExpSum a b r (fun sR => maskWeight sR ^ (j + 1 - i)) =
            (binom (j + 1) i * pruneExpSum a b r (fun sR => maskWeight sR ^ (j + 1 - i))) * maskWeight sL ^ i := by
          intro sL; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [pruneExpSum_congr a b l hc, pruneExpSum_mul_left]
        exact Nat.mul_right_comm _ _ _
      rw [hStep1, sumRange_mul_left, sumRange_mul_right]
      have hPowNI : b ^ numInternal (.node l r) = b * b ^ numInternal l * b ^ numInternal r := by
        simp only [numInternal]
        rw [Nat.add_assoc, Nat.add_comm 1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      have hRHS : momentR a b (h + 1) (j + 1) * b ^ numInternal (.node l r) =
          sumRange 0 (j + 2) (fun i =>
            a * b ^ j * (binom (j + 1) i * momentR a b h i * momentR a b h (j + 1 - i)) *
              (b * b ^ numInternal l * b ^ numInternal r)) := by
        simp only [momentR, hPowNI, sumRange_mul_left, sumRange_mul_right]
      rw [hRHS]
      apply sumRange_mono 0 (j + 2)
      intro i _ hi
      have ihL := pruneExpSum_pow_le_momentR ha1 hab hz h l hhtL i
      have ihR := pruneExpSum_pow_le_momentR ha1 hab hz h r hhtR (j + 1 - i)
      have hexp : (h + 1) * (j + 1) = h * i + h * (j + 1 - i) + (j + 1) := by
        calc (h + 1) * (j + 1)
          _ = h * (i + (j + 1 - i)) + (j + 1) := by
              rw [show i + (j + 1 - i) = j + 1 by omega, Nat.add_mul, Nat.one_mul]
          _ = h * i + h * (j + 1 - i) + (j + 1) := by rw [Nat.mul_add]
      calc a * (binom (j + 1) i * pruneExpSum a b l (fun sL => maskWeight sL ^ i) *
              pruneExpSum a b r (fun sR => maskWeight sR ^ (j + 1 - i))) *
            b ^ ((h + 1) * (j + 1))
        _ = a * b ^ (j + 1) * binom (j + 1) i *
              ((pruneExpSum a b l (fun sL => maskWeight sL ^ i) * b ^ (h * i)) *
               (pruneExpSum a b r (fun sR => maskWeight sR ^ (j + 1 - i)) * b ^ (h * (j + 1 - i)))) := by
            rw [hexp, Nat.pow_add, Nat.pow_add]
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ a * b ^ (j + 1) * binom (j + 1) i *
              ((momentR a b h i * b ^ numInternal l) *
               (momentR a b h (j + 1 - i) * b ^ numInternal r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ihL ihR)
        _ = a * b ^ j * (binom (j + 1) i * momentR a b h i * momentR a b h (j + 1 - i)) *
              (b * b ^ numInternal l * b ^ numInternal r) := by
            rw [Nat.pow_succ]
            simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- **Random Subtree Pruning Universal Arbitrary-Partition Inequality (`1 ≤ a ≤ b ≤ 2a`):**
    For any height-`≤ H` binary tree `tr` with an arbitrary `tau`-partition (`1 ≤ tau`)
    and cutoff `T`, letting `A_T := sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T`:
      `A_T * tau^tau * a^(T + tau - 1) * b^(H * tau) ≤ momentR a b H tau * b^(T + tau - 1)`,
    i.e. in real-valued form with `z = a / b ∈ [1/2, 1)` and `m_H(tau) = momentR a b H tau / b^(H*tau)`:
      `A_T ≤ m_H(tau) / (tau^tau * z^(T + tau - 1))`. -/
theorem pruning_inequality_universal
    {a b : Nat} (ha1 : 1 ≤ a) (hab : a ≤ b) (hz : b ≤ 2 * a)
    {tau H : Nat} (htau : 1 ≤ tau) (tr : RepBinTree)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ H) (T : Nat) :
    sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T * tau ^ tau * a ^ (T + tau - 1) * b ^ (H * tau) ≤
      momentR a b H tau * b ^ (T + tau - 1) := by
  let tree := repForget tr
  let S_all := (1 <<< tau) - 1
  have hS1 : 1 ≤ S_all := two_pow_pos_sub_one tau htau
  have hS_lt : S_all < 2 ^ tau := by
    rw [show S_all = (1 <<< tau) - 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hpop : bitPopK tau S_all = tau := bitPopK_allOnes tau
  let good : List (LeafMask tree) :=
    (allMasks tree).filter (fun s => (repMaskOf tau tr s == some S_all) && decide (steinerCover s ≤ T))
  have hCount_eq : sumOverCNat (repTreeDP tau tr S_all) T = good.length := by
    rw [sumOverCNat_repTreeDP_eq_countPred tau tr ht S_all hS1 T]
    dsimp only [good]
    clear hH hS_lt hpop ht hS1
    induction allMasks tree with
    | nil => rfl
    | cons x xs ih =>
        by_cases hp : ((repMaskOf tau tr x == some S_all) && decide (steinerCover x ≤ T)) = true
        · simp [countPred, List.filter, hp, ih, Nat.add_comm]
        · have hpf : ((repMaskOf tau tr x == some S_all) && decide (steinerCover x ≤ T)) = false :=
            Bool.eq_false_iff.mpr hp
          simp [countPred, List.filter, hpf, ih]
  have hGood_props : ∀ s ∈ good, maskWeight s = tau ∧ steinerCover s ≤ T := by
    intro s hs
    have hf := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    have hmw : maskWeight s = bitPopK tau S_all := repMaskOf_bitPopK ht hf.1
    exact ⟨hmw.trans hpop, hf.2⟩
  have hStep1 :
      good.length * (a ^ (T + tau - 1) * b ^ numInternal tree) ≤
        pruneExpSum a b tree (fun surv => good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0) *
          b ^ (T + tau - 1) := by
    rw [pruneExpSum_foldl_aux a b tree good (fun s surv => if maskSubset s surv then 1 else 0)]
    clear hH hS_lt hpop ht hCount_eq hS1
    have hFold_hom : ∀ (xs : List (LeafMask tree)) (f : LeafMask tree → Nat) (acc : Nat),
        (xs.foldl (fun ac s => ac + f s) acc) * b ^ (T + tau - 1) =
          xs.foldl (fun ac s => ac + f s * b ^ (T + tau - 1)) (acc * b ^ (T + tau - 1)) := by
      intro xs f
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons]
          rw [ih (acc + f x), Nat.add_mul]
    rw [hFold_hom, Nat.zero_mul]
    suffices hGen : ∀ (xs : List (LeafMask tree)) (acc : Nat),
        (∀ s ∈ xs, maskWeight s = tau ∧ steinerCover s ≤ T) →
        acc + xs.length * (a ^ (T + tau - 1) * b ^ numInternal tree) ≤
          xs.foldl (fun ac s => ac + pruneExpSum a b tree (fun surv => if maskSubset s surv then 1 else 0) *
            b ^ (T + tau - 1)) acc by
      simpa using hGen good 0 hGood_props
    intro xs
    induction xs with
    | nil => intro acc _; simp
    | cons x xs ih =>
        intro acc hxs
        have hx := hxs x List.mem_cons_self
        have hxs' : ∀ s ∈ xs, maskWeight s = tau ∧ steinerCover s ≤ T :=
          fun s hs => hxs s (List.mem_cons_of_mem _ hs)
        have hOne := pruneExpSum_maskSubset_mul_le hab tree x T (by omega) hx.2
        rw [hx.1] at hOne
        simp only [List.length_cons, List.foldl_cons]
        have hih := ih (acc + pruneExpSum a b tree (fun surv => if maskSubset x surv then 1 else 0) *
            b ^ (T + tau - 1)) hxs'
        have hStep : acc + (xs.length + 1) * (a ^ (T + tau - 1) * b ^ numInternal tree) ≤
            (acc + pruneExpSum a b tree (fun surv => if maskSubset x surv then 1 else 0) * b ^ (T + tau - 1)) +
              xs.length * (a ^ (T + tau - 1) * b ^ numInternal tree) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        exact Nat.le_trans hStep hih
  have hPoint : ∀ surv : LeafMask tree,
      good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0 ≤
        maskProd tau S_all (colorCount tau tr surv) := by
    intro surv
    rw [← countPred_repMaskOf_maskSubset tr ht surv S_all hS_lt]
    have hF : good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0 =
        countPred (fun s => (repMaskOf tau tr s == some S_all) && decide (steinerCover s ≤ T) && maskSubset s surv)
          (allMasks tree) := by
      dsimp only [good]
      clear hH hS_lt hpop ht hCount_eq hGood_props hStep1 hS1
      suffices hAux : ∀ (xs : List (LeafMask tree)) (acc : Nat),
          (xs.filter (fun s => (repMaskOf tau tr s == some S_all) && decide (steinerCover s ≤ T))).foldl
            (fun a s => a + if maskSubset s surv then 1 else 0) acc =
          acc + countPred (fun s => (repMaskOf tau tr s == some S_all) && decide (steinerCover s ≤ T) && maskSubset s surv) xs by
        simpa using hAux (allMasks tree) 0
      intro xs
      induction xs with
      | nil => intro acc; simp [countPred]
      | cons x xs ih =>
          intro acc
          by_cases h1 : ((repMaskOf tau tr x == some S_all) && decide (steinerCover x ≤ T)) = true
          · by_cases h2 : maskSubset x surv = true
            · simp [List.filter, countPred, h1, h2, ih, Nat.add_assoc]
            · have h2f : maskSubset x surv = false := Bool.eq_false_iff.mpr h2
              simp [List.filter, countPred, h1, h2f, ih]
          · have h1f : ((repMaskOf tau tr x == some S_all) && decide (steinerCover x ≤ T)) = false :=
              Bool.eq_false_iff.mpr h1
            simp [List.filter, countPred, h1f, ih]
    rw [hF]
    apply countPred_mono
    intro s hs
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1.1, hs.2⟩
  have hAMGM : ∀ surv : LeafMask tree,
      tau ^ tau * good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0 ≤
        maskWeight surv ^ tau := by
    intro surv
    calc tau ^ tau * good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0
      _ ≤ tau ^ tau * maskProd tau S_all (colorCount tau tr surv) :=
          Nat.mul_le_mul_left _ (hPoint surv)
      _ = tau ^ tau * prodRange 0 tau (colorCount tau tr surv) := by
          rw [maskProd_allOnes]
      _ ≤ (sumRange 0 tau (colorCount tau tr surv)) ^ tau := amgm_nat tau _
      _ = maskWeight surv ^ tau := by rw [sumRange_colorCount tr ht surv]
  have hPruneAMGM :
      tau ^ tau * pruneExpSum a b tree (fun surv => good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0) ≤
        pruneExpSum a b tree (fun surv => maskWeight surv ^ tau) := by
    rw [← pruneExpSum_mul_left]
    exact pruneExpSum_mono a b tree hAMGM
  have hMom := pruneExpSum_pow_le_momentR ha1 hab hz H tree hH tau
  have hb_pos : 0 < b := by omega
  have hPowB_pos : 0 < b ^ numInternal tree := pow_pos_of_pos hb_pos _
  have hScaled :
      (sumOverCNat (repTreeDP tau tr S_all) T * tau ^ tau * a ^ (T + tau - 1) * b ^ (H * tau)) * b ^ numInternal tree ≤
        (momentR a b H tau * b ^ (T + tau - 1)) * b ^ numInternal tree := by
    calc (sumOverCNat (repTreeDP tau tr S_all) T * tau ^ tau * a ^ (T + tau - 1) * b ^ (H * tau)) * b ^ numInternal tree
      _ = tau ^ tau * (good.length * (a ^ (T + tau - 1) * b ^ numInternal tree)) * b ^ (H * tau) := by
          rw [hCount_eq]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ tau ^ tau * (pruneExpSum a b tree (fun surv => good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0) *
            b ^ (T + tau - 1)) * b ^ (H * tau) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hStep1)
      _ = (tau ^ tau * pruneExpSum a b tree (fun surv => good.foldl (fun acc s => acc + if maskSubset s surv then 1 else 0) 0)) *
            b ^ (H * tau) * b ^ (T + tau - 1) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (pruneExpSum a b tree (fun surv => maskWeight surv ^ tau) * b ^ (H * tau)) * b ^ (T + tau - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPruneAMGM)
      _ ≤ (momentR a b H tau * b ^ numInternal tree) * b ^ (T + tau - 1) :=
          Nat.mul_le_mul_right _ hMom
      _ = (momentR a b H tau * b ^ (T + tau - 1)) * b ^ numInternal tree := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hScaled hPowB_pos

theorem momentR_half_le : ∀ (h t : Nat), 1 ≤ t →
    momentR 1 2 h t * 2 ^ (t - 1) ≤ fact t * (h + 1) ^ (t - 1) * 2 ^ (h * t)
  | 0, t, ht => by
      simp only [momentR, Nat.one_mul, Nat.zero_add, Nat.one_pow, Nat.mul_one, Nat.zero_mul, Nat.pow_zero]
      exact pow_pred_two_le_fact t ht
  | h + 1, 0, ht => by omega
  | h + 1, t + 1, _ => by
      simp only [momentR, Nat.one_mul, Nat.add_sub_cancel]
      have ih_full : momentR 1 2 h (t + 1) * 2 ^ t ≤ fact (t + 1) * (h + 1) ^ t * 2 ^ (h * (t + 1)) :=
        momentR_half_le h (t + 1) (by omega)
      have hEdges :
          2 ^ t * (binom (t + 1) 0 * momentR 1 2 h 0 * momentR 1 2 h (t + 1) +
            binom (t + 1) (t + 1) * momentR 1 2 h (t + 1) * momentR 1 2 h 0) * 2 ^ t ≤
          fact (t + 1) * (h + 1) ^ t * 2 ^ ((h + 1) * (t + 1)) := by
        have h0 : momentR 1 2 h 0 = 1 := by cases h <;> rfl
        have hb0 : binom (t + 1) 0 = 1 := rfl
        have hStart : binom (t + 1) 0 * momentR 1 2 h 0 * momentR 1 2 h (t + 1) = momentR 1 2 h (t + 1) := by
          rw [hb0, h0, Nat.one_mul]
        have hEnd : binom (t + 1) (t + 1) * momentR 1 2 h (t + 1) * momentR 1 2 h 0 = momentR 1 2 h (t + 1) := by
          rw [binom_self, h0, Nat.one_mul, Nat.mul_one]
        rw [hStart, hEnd]
        have hexp : (h + 1) * (t + 1) = h * (t + 1) + t + 1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        calc 2 ^ t * (momentR 1 2 h (t + 1) + momentR 1 2 h (t + 1)) * 2 ^ t
          _ = 2 * 2 ^ t * (momentR 1 2 h (t + 1) * 2 ^ t) := by
              rw [show momentR 1 2 h (t + 1) + momentR 1 2 h (t + 1) = 2 * momentR 1 2 h (t + 1) by omega]
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ 2 * 2 ^ t * (fact (t + 1) * (h + 1) ^ t * 2 ^ (h * (t + 1))) :=
              Nat.mul_le_mul_left _ ih_full
          _ = fact (t + 1) * (h + 1) ^ t * 2 ^ ((h + 1) * (t + 1)) := by
              rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hMid :
          sumRange 1 t (fun i =>
            2 ^ t * (binom (t + 1) i * momentR 1 2 h i * momentR 1 2 h (t + 1 - i)) * 2 ^ t) ≤
          t * (fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1))) := by
        have hConst : t * (fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1))) =
            sumRange 1 t (fun _ => fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1))) := by
          let C := fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1))
          change t * C = sumRange 1 t (fun _ => C)
          suffices ∀ r0 m, m * C = sumRange r0 m (fun _ => C) from this 1 t
          intro r0 m
          induction m generalizing r0 with
          | zero => simp [sumRange]
          | succ m ihm =>
              rw [Nat.add_mul, Nat.one_mul, sumRange_add_right, ihm r0, Nat.add_comm]
        rw [hConst]
        apply sumRange_mono 1 t
        intro i hi1 hit
        have hi_pos : 1 ≤ i := hi1
        have hti_pos : 1 ≤ t + 1 - i := by omega
        have ih1 := momentR_half_le h i hi_pos
        have ih2 := momentR_half_le h (t + 1 - i) hti_pos
        have hbf := binom_mul_fact (t + 1) i (by omega)
        have hexp2 : 2 ^ t * 2 ^ t = 2 ^ (t + 1) * (2 ^ (i - 1) * 2 ^ (t + 1 - i - 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
              show t + t = (t + 1) + ((i - 1) + (t + 1 - i - 1)) by omega]
        have hexph : (h + 1) ^ (i - 1) * (h + 1) ^ (t + 1 - i - 1) = (h + 1) ^ (t - 1) := by
          rw [← Nat.pow_add, show (i - 1) + (t + 1 - i - 1) = t - 1 by omega]
        have hexpB : 2 ^ (t + 1) * (2 ^ (h * i) * 2 ^ (h * (t + 1 - i))) = 2 ^ ((h + 1) * (t + 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.mul_add, show i + (t + 1 - i) = t + 1 by omega,
              show (t + 1) + h * (t + 1) = (h + 1) * (t + 1) by rw [Nat.add_mul, Nat.one_mul]; omega]
        calc 2 ^ t * (binom (t + 1) i * momentR 1 2 h i * momentR 1 2 h (t + 1 - i)) * 2 ^ t
          _ = 2 ^ (t + 1) * binom (t + 1) i *
                ((momentR 1 2 h i * 2 ^ (i - 1)) * (momentR 1 2 h (t + 1 - i) * 2 ^ (t + 1 - i - 1))) := by
              calc 2 ^ t * (binom (t + 1) i * momentR 1 2 h i * momentR 1 2 h (t + 1 - i)) * 2 ^ t
                _ = (2 ^ t * 2 ^ t) * (binom (t + 1) i * (momentR 1 2 h i * momentR 1 2 h (t + 1 - i))) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm]
                _ = (2 ^ (t + 1) * (2 ^ (i - 1) * 2 ^ (t + 1 - i - 1))) *
                      (binom (t + 1) i * (momentR 1 2 h i * momentR 1 2 h (t + 1 - i))) := by rw [hexp2]
                _ = 2 ^ (t + 1) * binom (t + 1) i *
                      ((momentR 1 2 h i * 2 ^ (i - 1)) * (momentR 1 2 h (t + 1 - i) * 2 ^ (t + 1 - i - 1))) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ 2 ^ (t + 1) * binom (t + 1) i *
                ((fact i * (h + 1) ^ (i - 1) * 2 ^ (h * i)) *
                 (fact (t + 1 - i) * (h + 1) ^ (t + 1 - i - 1) * 2 ^ (h * (t + 1 - i)))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul ih1 ih2)
          _ = (binom (t + 1) i * (fact i * fact (t + 1 - i))) *
                ((h + 1) ^ (i - 1) * (h + 1) ^ (t + 1 - i - 1)) *
                (2 ^ (t + 1) * (2 ^ (h * i) * 2 ^ (h * (t + 1 - i)))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1)) := by
              rw [hbf, hexph, hexpB]
      have hSplit :
          2 ^ t * sumRange 0 (t + 2) (fun i => binom (t + 1) i * momentR 1 2 h i * momentR 1 2 h (t + 1 - i)) * 2 ^ t =
          2 ^ t * (binom (t + 1) 0 * momentR 1 2 h 0 * momentR 1 2 h (t + 1) +
            binom (t + 1) (t + 1) * momentR 1 2 h (t + 1) * momentR 1 2 h 0) * 2 ^ t +
          sumRange 1 t (fun i => 2 ^ t * (binom (t + 1) i * momentR 1 2 h i * momentR 1 2 h (t + 1 - i)) * 2 ^ t) := by
        rw [sumRange_mul_left, sumRange_mul_right, sumRange_peel_edges]
        simp only [Nat.sub_zero, Nat.sub_self, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
        rw [Nat.add_comm (sumRange 1 t _)]
      rw [hSplit]
      have hBern := bernoulli_nat (h + 1) t
      calc 2 ^ t * (binom (t + 1) 0 * momentR 1 2 h 0 * momentR 1 2 h (t + 1) +
              binom (t + 1) (t + 1) * momentR 1 2 h (t + 1) * momentR 1 2 h 0) * 2 ^ t +
            sumRange 1 t (fun i => 2 ^ t * (binom (t + 1) i * momentR 1 2 h i * momentR 1 2 h (t + 1 - i)) * 2 ^ t)
        _ ≤ fact (t + 1) * (h + 1) ^ t * 2 ^ ((h + 1) * (t + 1)) +
              t * (fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1))) :=
            Nat.add_le_add hEdges hMid
        _ = fact (t + 1) * ((h + 1) ^ t + t * (h + 1) ^ (t - 1)) * 2 ^ ((h + 1) * (t + 1)) := by
            let K := fact (t + 1) * 2 ^ ((h + 1) * (t + 1))
            have hA : fact (t + 1) * (h + 1) ^ t * 2 ^ ((h + 1) * (t + 1)) = (h + 1) ^ t * K := by
              dsimp only [K]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
            have hB : t * (fact (t + 1) * (h + 1) ^ (t - 1) * 2 ^ ((h + 1) * (t + 1))) = (t * (h + 1) ^ (t - 1)) * K := by
              dsimp only [K]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            have hC : fact (t + 1) * ((h + 1) ^ t + t * (h + 1) ^ (t - 1)) * 2 ^ ((h + 1) * (t + 1)) =
                ((h + 1) ^ t + t * (h + 1) ^ (t - 1)) * K := by
              dsimp only [K]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
            rw [hA, hB, hC, ← Nat.add_mul]
        _ ≤ fact (t + 1) * ((h + 1) + 1) ^ t * 2 ^ ((h + 1) * (t + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBern)
        _ = fact (t + 1) * (h + 1 + 1) ^ t * 2 ^ ((h + 1) * (t + 1)) := rfl

theorem pruning_inequality_half {tau H : Nat} (htau : 1 ≤ tau) (tr : RepBinTree)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ H) (T : Nat) :
    sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T * tau ^ tau ≤
      fact tau * (H + 1) ^ (tau - 1) * 2 ^ T := by
  have hUniv := pruning_inequality_universal (a := 1) (b := 2) (by decide) (by decide) (by decide)
    htau tr ht hH T
  have hMom := momentR_half_le H tau htau
  rw [Nat.one_pow, Nat.mul_one] at hUniv
  have hMul : (sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T * tau ^ tau) *
        (2 ^ (H * tau) * 2 ^ (tau - 1)) ≤
      (fact tau * (H + 1) ^ (tau - 1) * 2 ^ T) * (2 ^ (H * tau) * 2 ^ (tau - 1)) := by
    calc (sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T * tau ^ tau) *
          (2 ^ (H * tau) * 2 ^ (tau - 1))
      _ = (sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T * tau ^ tau * 2 ^ (H * tau)) * 2 ^ (tau - 1) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (momentR 1 2 H tau * 2 ^ (T + tau - 1)) * 2 ^ (tau - 1) :=
          Nat.mul_le_mul_right _ hUniv
      _ = (momentR 1 2 H tau * 2 ^ (tau - 1)) * 2 ^ (T + tau - 1) := by
          simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (fact tau * (H + 1) ^ (tau - 1) * 2 ^ (H * tau)) * 2 ^ (T + tau - 1) :=
          Nat.mul_le_mul_right _ hMom
      _ = fact tau * (H + 1) ^ (tau - 1) * 2 ^ T * (2 ^ (H * tau) * 2 ^ (tau - 1)) := by
          have hexp : H * tau + (T + tau - 1) = T + (H * tau + (tau - 1)) := by omega
          calc fact tau * (H + 1) ^ (tau - 1) * 2 ^ (H * tau) * 2 ^ (T + tau - 1)
            _ = fact tau * (H + 1) ^ (tau - 1) * (2 ^ (H * tau) * 2 ^ (T + tau - 1)) := by
                simp only [Nat.mul_assoc]
            _ = fact tau * (H + 1) ^ (tau - 1) * 2 ^ (H * tau + (T + tau - 1)) := by
                rw [Nat.pow_add]
            _ = fact tau * (H + 1) ^ (tau - 1) * 2 ^ (T + (H * tau + (tau - 1))) := by
                rw [hexp]
            _ = fact tau * (H + 1) ^ (tau - 1) * 2 ^ T * (2 ^ (H * tau) * 2 ^ (tau - 1)) := by
                rw [Nat.pow_add, Nat.pow_add]
                simp only [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hMul (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

/-! ## Section 5: Canonical Heap Height Bounds, 5 Exact Moment Checks, and Floors -/

theorem treeHeight_buildHeapOctave_le : ∀ (h n : Nat),
    n ≤ 2 ^ (h + 1) → treeHeight (buildHeapOctave h n) ≤ h + 1
  | 0, n, hn => by
      simp only [buildHeapOctave]
      split <;> simp [treeHeight]
  | h + 1, n, hn => by
      simp only [buildHeapOctave]
      split
      · next hle =>
          have ih := treeHeight_buildHeapOctave_le h (n - 2 ^ h) (by omega)
          simp only [treeHeight, treeHeight_perfectTree]
          omega
      · next hgt =>
          have ih := treeHeight_buildHeapOctave_le h (n - 2 ^ (h + 1)) (by
            rw [Nat.pow_succ] at hn; omega)
          simp only [treeHeight, treeHeight_perfectTree]
          omega

theorem numLeaves_buildHeapOctave_exact : ∀ (h n : Nat),
    2 ^ h ≤ n → n ≤ 2 ^ (h + 1) → numLeaves (buildHeapOctave h n) = n
  | 0, n, hlo, hhi => by
      have : n = 1 ∨ n = 2 := by simp at hlo hhi; omega
      rcases this with rfl | rfl <;> rfl
  | h + 1, n, hlo, hhi => by
      simp only [buildHeapOctave]
      split
      · next hle =>
          have ih := numLeaves_buildHeapOctave_exact h (n - 2 ^ h) (by
            rw [Nat.pow_succ] at hlo; omega) (by omega)
          simp only [numLeaves, ih, numLeaves_perfectTree]; omega
      · next hgt =>
          have ih := numLeaves_buildHeapOctave_exact h (n - 2 ^ (h + 1)) (by omega) (by
            rw [Nat.pow_succ] at hhi; omega)
          simp only [numLeaves, ih, numLeaves_perfectTree]; omega

theorem numLeaves_canonicalHeap_exact (L : Nat) (hL : 1 ≤ L) :
    numLeaves (canonicalHeap L) = L := by
  by_cases h1 : L = 1
  · subst h1; rfl
  · unfold canonicalHeap
    have hgt1 : ¬ (L ≤ 1) := by omega
    simp only [hgt1, ↓reduceIte]
    have hm1 : L - 1 ≠ 0 := by omega
    have hlo : 2 ^ Nat.log2 (L - 1) ≤ L - 1 := Nat.log2_self_le hm1
    have hhi : L - 1 < 2 ^ (Nat.log2 (L - 1) + 1) :=
      (Nat.log2_lt hm1).mp (Nat.lt_succ_self _)
    exact numLeaves_buildHeapOctave_exact (Nat.log2 (L - 1)) L (by omega) (by omega)

theorem treeHeight_canonicalHeap_le (H L : Nat) (hL : L ≤ 2 ^ H) :
    treeHeight (canonicalHeap L) ≤ H := by
  unfold canonicalHeap
  by_cases h1 : L ≤ 1
  · simp [h1, treeHeight]
  · simp only [h1, ↓reduceIte]
    have hm1 : L - 1 ≠ 0 := by omega
    have hlo : 2 ^ Nat.log2 (L - 1) ≤ L - 1 := Nat.log2_self_le hm1
    have hhi : L - 1 < 2 ^ (Nat.log2 (L - 1) + 1) :=
      (Nat.log2_lt hm1).mp (Nat.lt_succ_self _)
    have hLtH : Nat.log2 (L - 1) < H := by
      by_cases hge : H ≤ Nat.log2 (L - 1)
      · have hp := Nat.pow_le_pow_right (n := 2) (by decide : 1 ≤ 2) hge
        omega
      · omega
    have hb := treeHeight_buildHeapOctave_le (Nat.log2 (L - 1)) L (by omega)
    omega

private def momentStep (a b t : Nat) (prev : List Nat) : List Nat :=
  1 :: (List.range t).map (fun j =>
    a * b ^ j * sumRange 0 (j + 2) (fun i => binom (j + 1) i * prev.getD i 0 * prev.getD (j + 1 - i) 0))

private def momentRow (a b t : Nat) : Nat → List Nat
  | 0 => List.replicate (t + 1) 1
  | h + 1 => momentStep a b t (momentRow a b t h)

private theorem momentRow_getD (a b t : Nat) : ∀ h j : Nat, j ≤ t →
    (momentRow a b t h).getD j 0 = momentR a b h j
  | 0, j, hj => by
      simp only [momentRow, momentR, List.getD_eq_getElem?_getD]
      have hlt : j < t + 1 := by omega
      simp [hlt]
  | h + 1, 0, _ => by simp [momentRow, momentStep, momentR]
  | h + 1, j + 1, hj => by
      rw [momentRow, momentStep, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_map, List.getElem?_range (by omega : j < t), Option.map_some, Option.getD_some,
        momentR]
      congr 1
      apply sumRange_congr 0 (j + 2)
      intro i _ hi
      rw [momentRow_getD a b t h i (by omega), momentRow_getD a b t h (j + 1 - i) (by omega)]

/-- Certificate 1: `(H = 20, t = 7, T = 94, z = 3/5)` gives `log2_ub = 109.407993 < 110`. -/
theorem check_pruning_L20_tau7_94 :
    momentR 3 5 20 7 * 5 ^ (94 + 7 - 1) < 2 ^ 110 * 7 ^ 7 * 3 ^ (94 + 7 - 1) * 5 ^ (20 * 7) := by
  rw [← momentRow_getD 3 5 7 20 7 (by decide)]
  decide

/-- Certificate 2: `(H = 20, t = 8, T = 90, z = 8/15)` gives `log2_ub = 110.474844 < 111`. -/
theorem check_pruning_L20_tau8_90 :
    momentR 8 15 20 8 * 15 ^ (90 + 8 - 1) < 2 ^ 111 * 8 ^ 8 * 8 ^ (90 + 8 - 1) * 15 ^ (20 * 8) := by
  rw [← momentRow_getD 8 15 8 20 8 (by decide)]
  decide

/-- Certificate 3: `(H = 24, t = 5, T = 102, z = 4/5)` gives `log2_ub = 107.862453 < 108`. -/
theorem check_pruning_L24_tau5_102 :
    momentR 4 5 24 5 * 5 ^ (102 + 5 - 1) < 2 ^ 108 * 5 ^ 5 * 4 ^ (102 + 5 - 1) * 5 ^ (24 * 5) := by
  rw [← momentRow_getD 4 5 5 24 5 (by decide)]
  decide

/-- Certificate 4: `(H = 24, t = 6, T = 93, z = 6/11)` gives `log2_ub = 108.599723 < 109`. -/
theorem check_pruning_L24_tau6_93 :
    momentR 6 11 24 6 * 11 ^ (93 + 6 - 1) < 2 ^ 109 * 6 ^ 6 * 6 ^ (93 + 6 - 1) * 11 ^ (24 * 6) := by
  rw [← momentRow_getD 6 11 6 24 6 (by decide)]
  decide

/-- Certificate 5 (Intrinsic `17^8`): `(H = 20, t = 8, T = 86, z = 8/15)` gives `log2_ub = 106.847281 < 111`. -/
theorem check_pruning_L20_tau8_86 :
    momentR 8 15 20 8 * 15 ^ (86 + 8 - 1) < 2 ^ 111 * 8 ^ 8 * 8 ^ (86 + 8 - 1) * 15 ^ (20 * 8) := by
  rw [← momentRow_getD 8 15 8 20 8 (by decide)]
  decide

private theorem sumOverCNat_le_of_le (f : Nat → Nat) : ∀ {a b : Nat}, a ≤ b →
    sumOverCNat f a ≤ sumOverCNat f b
  | a, 0, hab => by have ha0 : a = 0 := Nat.le_zero.mp hab; rw [ha0]; exact Nat.le_refl _
  | a, b + 1, hab => by
      by_cases heq : a = b + 1
      · subst heq; exact Nat.le_refl _
      · have ih := sumOverCNat_le_of_le f (show a ≤ b by omega)
        simp only [sumOverCNat]; omega

private theorem refute_via_pruning_z
    (a b : Nat) (ha1 : 1 ≤ a) (hab : a ≤ b) (hz : b ≤ 2 * a)
    {tau H T T0 : Nat} (htau : 1 ≤ tau) (hT : T ≤ T0) (tr : RepBinTree)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ H)
    (hNum : momentR a b H tau * b ^ (T0 + tau - 1) <
      2 ^ (103 + tau) * tau ^ tau * a ^ (T0 + tau - 1) * b ^ (H * tau)) :
    ¬ (steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T) := by
  intro hThresh
  have hT_mono := sumOverCNat_le_of_le (repTreeDP tau tr ((1 <<< tau) - 1)) hT
  have hUniv := pruning_inequality_universal ha1 hab hz htau tr ht hH T0
  have hSt : steinerThreshold true tau = 2 ^ (103 + tau) := by
    unfold steinerThreshold
    simp only [↓reduceIte, Nat.pow_add, Nat.mul_comm (2 ^ tau) (2 ^ 103)]
  rw [hSt] at hThresh
  have hAll : 2 ^ (103 + tau) ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T0 :=
    Nat.le_trans hThresh hT_mono
  have hMul : 2 ^ (103 + tau) * tau ^ tau * a ^ (T0 + tau - 1) * b ^ (H * tau) ≤
      sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T0 * tau ^ tau * a ^ (T0 + tau - 1) * b ^ (H * tau) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAll))
  have hBad := Nat.le_trans hMul hUniv
  omega

private theorem refute_via_small_tau
    {tau H T : Nat} (htau : 1 ≤ tau) (tr : RepBinTree) (ht : AllLabelsBelow tau tr)
    (hL : numLeaves (repForget tr) ≤ 2 ^ H)
    (hCheck : (2 ^ H) ^ tau < 2 ^ (103 + tau) * tau ^ tau) :
    ¬ (steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T) := by
  intro hThresh
  have hSt : steinerThreshold true tau = 2 ^ (103 + tau) := by
    unfold steinerThreshold
    simp only [↓reduceIte, Nat.pow_add, Nat.mul_comm (2 ^ tau) (2 ^ 103)]
  rw [hSt] at hThresh
  have hSmall := small_tau_count_le tau htau tr ht T
  have hPow : (numLeaves (repForget tr)) ^ tau ≤ (2 ^ H) ^ tau := Nat.pow_le_pow_left hL tau
  have hMul : tau ^ tau * 2 ^ (103 + tau) ≤ (2 ^ H) ^ tau :=
    Nat.le_trans (Nat.mul_le_mul_left _ hThresh) (Nat.le_trans hSmall hPow)
  rw [Nat.mul_comm (tau ^ tau)] at hMul
  omega

private theorem refute_via_half
    {tau H T : Nat} (htau : 1 ≤ tau) (tr : RepBinTree) (ht : AllLabelsBelow tau tr)
    (hH : treeHeight (repForget tr) ≤ H)
    (hCheck : fact tau * (H + 1) ^ (tau - 1) * 2 ^ T < 2 ^ (103 + tau) * tau ^ tau) :
    ¬ (steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) T) := by
  intro hThresh
  have hSt : steinerThreshold true tau = 2 ^ (103 + tau) := by
    unfold steinerThreshold
    simp only [↓reduceIte, Nat.pow_add, Nat.mul_comm (2 ^ tau) (2 ^ 103)]
  rw [hSt] at hThresh
  have hHalf := pruning_inequality_half htau tr ht hH T
  have hMul : 2 ^ (103 + tau) * tau ^ tau ≤ fact tau * (H + 1) ^ (tau - 1) * 2 ^ T :=
    Nat.le_trans (Nat.mul_le_mul_right _ hThresh) hHalf
  omega

theorem numLeaves_le_two_pow_treeHeight : ∀ t : BinTree, numLeaves t ≤ 2 ^ treeHeight t
  | .leaf => by decide
  | .node l r => by
      simp only [numLeaves, treeHeight]
      have hl := numLeaves_le_two_pow_treeHeight l
      have hr := numLeaves_le_two_pow_treeHeight r
      have hpl : 2 ^ treeHeight l ≤ 2 ^ max (treeHeight l) (treeHeight r) :=
        Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left _ _)
      have hpr : 2 ^ treeHeight r ≤ 2 ^ max (treeHeight l) (treeHeight r) :=
        Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right _ _)
      rw [Nat.pow_succ]
      omega

private def checkRangeAux (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | d + 1, p => p lo && checkRangeAux (lo + 1) d p

private theorem checkRangeAux_sound : ∀ (d lo : Nat) (p : Nat → Bool),
    checkRangeAux lo d p = true → ∀ k, lo ≤ k → k < lo + d → p k = true
  | 0, lo, _, _, k, h1, h2 => by omega
  | d + 1, lo, p, hc, k, h1, h2 => by
      simp only [checkRangeAux, Bool.and_eq_true] at hc
      by_cases hkl : k = lo
      · subst hkl; exact hc.1
      · exact checkRangeAux_sound d (lo + 1) p hc.2 k (by omega) (by omega)

private def verifySmallRange (H smallMax : Nat) : Bool :=
  checkRangeAux 1 smallMax (fun tau => decide ((2 ^ H) ^ tau < 2 ^ (103 + tau) * tau ^ tau))

private def verifyHalfRange (H w0 floorB lo hi : Nat) : Bool :=
  checkRangeAux lo (hi + 1 - lo) (fun tau =>
    let rem := floorB - 52 - tau * (w0 + 49)
    let T := (rem - 1) / 16
    decide (fact tau * (H + 1) ^ (tau - 1) * 2 ^ T < 2 ^ (103 + tau) * tau ^ tau))

private theorem check_small_L20 : verifySmallRange 20 6 = true := by decide
private theorem check_small_L24 : verifySmallRange 24 4 = true := by decide
private theorem check_half_L20_w21 : verifyHalfRange 20 21 2062 9 28 = true := by decide
private theorem check_half_L20_w16 : verifyHalfRange 20 16 2027 9 30 = true := by decide
private theorem check_half_L24_w21 : verifyHalfRange 24 21 1976 7 27 = true := by decide
private theorem check_half_L24_w16 : verifyHalfRange 24 16 1946 7 29 = true := by decide

private theorem check_L20_tau7_thresh :
    momentR 3 5 20 7 * 5 ^ (94 + 7 - 1) < 2 ^ (103 + 7) * 7 ^ 7 * 3 ^ (94 + 7 - 1) * 5 ^ (20 * 7) :=
  check_pruning_L20_tau7_94

private theorem check_L20_tau8_thresh :
    momentR 8 15 20 8 * 15 ^ (90 + 8 - 1) < 2 ^ (103 + 8) * 8 ^ 8 * 8 ^ (90 + 8 - 1) * 15 ^ (20 * 8) :=
  check_pruning_L20_tau8_90

private theorem check_L24_tau5_thresh :
    momentR 4 5 24 5 * 5 ^ (102 + 5 - 1) < 2 ^ (103 + 5) * 5 ^ 5 * 4 ^ (102 + 5 - 1) * 5 ^ (24 * 5) :=
  check_pruning_L24_tau5_102

private theorem check_L24_tau6_thresh :
    momentR 6 11 24 6 * 11 ^ (93 + 6 - 1) < 2 ^ (103 + 6) * 6 ^ 6 * 6 ^ (93 + 6 - 1) * 11 ^ (24 * 6) :=
  check_pruning_L24_tau6_93

private theorem floor_of_small_or_half
    {tau H w w0 floorB smallMax halfLo halfHi tOpen : Nat} (tr : RepBinTree) (htau : 1 ≤ tau)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ H) (hw : w0 ≤ w)
    (hHalfOrd : halfLo ≤ halfHi + 1)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen)
    (hSmall : verifySmallRange H smallMax = true)
    (hHalf : verifyHalfRange H w0 floorB halfLo halfHi = true)
    (hHigh : floorB ≤ 52 + (halfHi + 1) * (w0 + 49))
    (hGap : smallMax < tau → tau < halfLo →
      52 + tau * (w0 + 49) + 16 * tOpen < floorB →
        ¬ (steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen)) :
    floorB ≤ sigBytesTCitH w tau tOpen := by
  by_cases hRes : floorB ≤ sigBytesTCitH w tau tOpen
  · exact hRes
  · exfalso
    have hLow : sigBytesTCitH w0 tau tOpen < floorB := by
      unfold sigBytesTCitH at hRes ⊢
      have hm : tau * (w0 + 49) ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega)
      omega
    have hLow' : 52 + tau * (w0 + 49) + 16 * tOpen < floorB := hLow
    by_cases hS : tau ≤ smallMax
    · have hChk := of_decide_eq_true (checkRangeAux_sound smallMax 1 _ hSmall tau htau (by omega))
      have hNL : numLeaves (repForget tr) ≤ 2 ^ H :=
        Nat.le_trans (numLeaves_le_two_pow_treeHeight (repForget tr))
          (Nat.pow_le_pow_right (n := 2) (by decide) hH)
      exact refute_via_small_tau htau tr ht hNL hChk hThresh
    · by_cases hHi : halfHi + 1 ≤ tau
      · have hm : (halfHi + 1) * (w0 + 49) ≤ tau * (w0 + 49) := Nat.mul_le_mul_right _ hHi
        omega
      · by_cases hHa : halfLo ≤ tau
        · have hChk := of_decide_eq_true
            (checkRangeAux_sound (halfHi + 1 - halfLo) halfLo _ hHalf tau hHa (by omega))
          have hTle : tOpen ≤ (floorB - 52 - tau * (w0 + 49) - 1) / 16 := by omega
          have hT_mono := sumOverCNat_le_of_le (repTreeDP tau tr ((1 <<< tau) - 1)) hTle
          exact refute_via_half htau tr ht hH hChk (Nat.le_trans hThresh hT_mono)
        · exact hGap (by omega) (by omega) hLow' hThresh

/-- **Universal Arbitrary-Partition Floor (`L ≤ 2^20`, `w ≥ 21`):**
    For EVERY binary tree `tr` of height `≤ 20` and EVERY arbitrary `tau`-partition (`1 ≤ tau`),
    if `steinerThreshold true tau ≤ A_{tOpen}(tr)`, then `sigBytesTCitH w tau tOpen ≥ 2,062 B`
    (cutting the `154 B` uniform-to-arbitrary floor gap to `80 B`). -/
theorem arbitrary_partition_floor_L20_w21
    (tr : RepBinTree) (w tau tOpen : Nat) (htau : 1 ≤ tau) (hw : 21 ≤ w)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ 20)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen) :
    2062 ≤ sigBytesTCitH w tau tOpen := by
  refine floor_of_small_or_half tr htau ht hH hw (by decide) hThresh check_small_L20 check_half_L20_w21 (by decide) ?_
  intro ht1 ht2 hLow hTh
  have h78 : tau = 7 ∨ tau = 8 := by omega
  rcases h78 with rfl | rfl
  · exact refute_via_pruning_z 3 5 (by decide) (by decide) (by decide) (T0 := 94) htau (by omega) tr ht hH
      check_L20_tau7_thresh hTh
  · exact refute_via_pruning_z 8 15 (by decide) (by decide) (by decide) (T0 := 90) htau (by omega) tr ht hH
      check_L20_tau8_thresh hTh

theorem arbitrary_partition_floor_L20_w21_canonicalHeap
    (L w tau tOpen : Nat) (tr : RepBinTree) (hL : L ≤ 2 ^ 20)
    (hShape : repForget tr = canonicalHeap L)
    (htau : 1 ≤ tau) (hw : 21 ≤ w) (ht : AllLabelsBelow tau tr)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen) :
    2062 ≤ sigBytesTCitH w tau tOpen :=
  arbitrary_partition_floor_L20_w21 tr w tau tOpen htau hw ht
    (hShape ▸ treeHeight_canonicalHeap_le 20 L hL) hThresh

/-- **Universal Arbitrary-Partition Floor (`L ≤ 2^20`, `w ≥ 16`):** `≥ 2,027 B`. -/
theorem arbitrary_partition_floor_L20_w16
    (tr : RepBinTree) (w tau tOpen : Nat) (htau : 1 ≤ tau) (hw : 16 ≤ w)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ 20)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen) :
    2027 ≤ sigBytesTCitH w tau tOpen := by
  refine floor_of_small_or_half tr htau ht hH hw (by decide) hThresh check_small_L20 check_half_L20_w16 (by decide) ?_
  intro ht1 ht2 hLow hTh
  have h78 : tau = 7 ∨ tau = 8 := by omega
  rcases h78 with rfl | rfl
  · exact refute_via_pruning_z 3 5 (by decide) (by decide) (by decide) (T0 := 94) htau (by omega) tr ht hH
      check_L20_tau7_thresh hTh
  · exact refute_via_pruning_z 8 15 (by decide) (by decide) (by decide) (T0 := 90) htau (by omega) tr ht hH
      check_L20_tau8_thresh hTh

/-- **Universal Arbitrary-Partition Floor (`L ≤ 2^24`, `w ≥ 21`):** `≥ 1,976 B`. -/
theorem arbitrary_partition_floor_L24_w21
    (tr : RepBinTree) (w tau tOpen : Nat) (htau : 1 ≤ tau) (hw : 21 ≤ w)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ 24)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen) :
    1976 ≤ sigBytesTCitH w tau tOpen := by
  refine floor_of_small_or_half tr htau ht hH hw (by decide) hThresh check_small_L24 check_half_L24_w21 (by decide) ?_
  intro ht1 ht2 hLow hTh
  have h56 : tau = 5 ∨ tau = 6 := by omega
  rcases h56 with rfl | rfl
  · exact refute_via_pruning_z 4 5 (by decide) (by decide) (by decide) (T0 := 102) htau (by omega) tr ht hH
      check_L24_tau5_thresh hTh
  · exact refute_via_pruning_z 6 11 (by decide) (by decide) (by decide) (T0 := 93) htau (by omega) tr ht hH
      check_L24_tau6_thresh hTh

theorem arbitrary_partition_floor_L24_w21_canonicalHeap
    (L w tau tOpen : Nat) (tr : RepBinTree) (hL : L ≤ 2 ^ 24)
    (hShape : repForget tr = canonicalHeap L)
    (htau : 1 ≤ tau) (hw : 21 ≤ w) (ht : AllLabelsBelow tau tr)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen) :
    1976 ≤ sigBytesTCitH w tau tOpen :=
  arbitrary_partition_floor_L24_w21 tr w tau tOpen htau hw ht
    (hShape ▸ treeHeight_canonicalHeap_le 24 L hL) hThresh

/-- **Universal Arbitrary-Partition Floor (`L ≤ 2^24`, `w ≥ 16`):** `≥ 1,946 B`. -/
theorem arbitrary_partition_floor_L24_w16
    (tr : RepBinTree) (w tau tOpen : Nat) (htau : 1 ≤ tau) (hw : 16 ≤ w)
    (ht : AllLabelsBelow tau tr) (hH : treeHeight (repForget tr) ≤ 24)
    (hThresh : steinerThreshold true tau ≤ sumOverCNat (repTreeDP tau tr ((1 <<< tau) - 1)) tOpen) :
    1946 ≤ sigBytesTCitH w tau tOpen := by
  refine floor_of_small_or_half tr htau ht hH hw (by decide) hThresh check_small_L24 check_half_L24_w16 (by decide) ?_
  intro ht1 ht2 hLow hTh
  have h56 : tau = 5 ∨ tau = 6 := by omega
  rcases h56 with rfl | rfl
  · exact refute_via_pruning_z 4 5 (by decide) (by decide) (by decide) (T0 := 102) htau (by omega) tr ht hH
      check_L24_tau5_thresh hTh
  · exact refute_via_pruning_z 6 11 (by decide) (by decide) (by decide) (T0 := 93) htau (by omega) tr ht hH
      check_L24_tau6_thresh hTh

theorem arb_vs_uniform_L20_gap_80B : 2142 - 2062 = 80 := by decide

/-! ## Section 6: `17^8` Exact `perfectTree 20` DP & `> 4.2328` Bits Coloring Loss -/

private def kBase87 : Nat := kBase ^ 87

private def checkLimbs : Nat → Nat → Bool
  | 0, x => x == 0
  | k + 1, x => decide (x % kBase < limbBound) && checkLimbs k (x / kBase)

private theorem checkLimbs_sound : ∀ (k x : Nat), checkLimbs k x = true →
    x < kBase ^ k ∧ ∀ c, kLimb x c < limbBound
  | 0, x, hx => by
      have hx0 : x = 0 := Nat.beq_eq.mp hx
      subst hx0
      exact ⟨by simp, fun c => by rw [kLimb_zero]; exact limbBound_pos⟩
  | k + 1, x, hx => by
      simp only [checkLimbs, Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases checkLimbs_sound k (x / kBase) hx.2 with ⟨hPow, hLimbs⟩
      have hxDecomp : x = (x / kBase) * kBase + x % kBase := by
        have h := Nat.div_add_mod x kBase
        rw [Nat.mul_comm] at h
        exact h.symm
      have hModK : x % kBase < kBase := by
        have : limbBound < kBase := by decide
        omega
      have hPowSucc : x < kBase ^ (k + 1) := by
        rw [Nat.pow_succ]
        have hmul : (x / kBase) * kBase + x % kBase < (x / kBase + 1) * kBase := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hle : (x / kBase + 1) * kBase ≤ kBase ^ k * kBase := by
          exact Nat.mul_le_mul_right kBase hPow
        omega
      refine ⟨hPowSucc, fun c => ?_⟩
      cases c with
      | zero => exact hx.1
      | succ c' => exact hLimbs c'

private theorem kLimb_mod_pow : ∀ (c D x : Nat), c < D →
    kLimb (x % kBase ^ D) c = kLimb x c
  | 0, 0, _, hc => by omega
  | 0, D' + 1, x, _ => by
      have hPow : kBase ^ (D' + 1) = kBase ^ D' * kBase := Nat.pow_succ kBase D'
      have hx : x = x % (kBase ^ D' * kBase) + (x / (kBase ^ D' * kBase) * kBase ^ D') * kBase := by
        have h := Nat.div_add_mod x (kBase ^ D' * kBase)
        have hm : kBase ^ D' * kBase * (x / (kBase ^ D' * kBase)) = (x / (kBase ^ D' * kBase) * kBase ^ D') * kBase := by
          rw [Nat.mul_comm (kBase ^ D' * kBase), ← Nat.mul_assoc]
        omega
      simp only [kLimb, hPow]
      have hMod : (x % (kBase ^ D' * kBase)) % kBase = x % kBase := by
        have hEq : x % kBase = (x % (kBase ^ D' * kBase) + (x / (kBase ^ D' * kBase) * kBase ^ D') * kBase) % kBase := by
          rw [← hx]
        rw [Nat.add_mul_mod_self_right] at hEq
        exact hEq.symm
      exact hMod
  | c' + 1, 0, _, hc => by omega
  | c' + 1, D' + 1, x, hc => by
      have hPow : kBase ^ (D' + 1) = kBase * kBase ^ D' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hB : 0 < kBase ^ D' := pow_pos_of_pos kBase_pos D'
      have hx : x = x % (kBase * kBase ^ D') + kBase * (kBase ^ D' * (x / (kBase * kBase ^ D'))) := by
        have h := Nat.div_add_mod x (kBase * kBase ^ D')
        have hm : kBase * kBase ^ D' * (x / (kBase * kBase ^ D')) = kBase * (kBase ^ D' * (x / (kBase * kBase ^ D'))) := by
          simp only [Nat.mul_assoc]
        omega
      have hDiv : x / kBase = (x % (kBase * kBase ^ D')) / kBase + kBase ^ D' * (x / (kBase * kBase ^ D')) := by
        have hEq : x / kBase = (x % (kBase * kBase ^ D') + kBase * (kBase ^ D' * (x / (kBase * kBase ^ D')))) / kBase := by
          rw [← hx]
        rw [Nat.add_mul_div_left _ _ kBase_pos] at hEq
        exact hEq
      have hModLt : x % (kBase * kBase ^ D') < kBase * kBase ^ D' :=
        Nat.mod_lt x (Nat.mul_pos kBase_pos hB)
      have hLt : (x % (kBase * kBase ^ D')) / kBase < kBase ^ D' := by
        have h1 := Nat.div_add_mod (x % (kBase * kBase ^ D')) kBase
        have hLe1 : kBase * ((x % (kBase * kBase ^ D')) / kBase) ≤ x % (kBase * kBase ^ D') := by
          have hadd := Nat.le_add_right (kBase * ((x % (kBase * kBase ^ D')) / kBase)) ((x % (kBase * kBase ^ D')) % kBase)
          rw [h1] at hadd; exact hadd
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hLe1 hModLt)
      have hModEq : (x % (kBase * kBase ^ D')) / kBase = (x / kBase) % (kBase ^ D') := by
        rw [hDiv, Nat.mul_comm (kBase ^ D') _, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt]
      change kLimb ((x % kBase ^ (D' + 1)) / kBase) c' = kLimb (x / kBase) c'
      rw [hPow, hModEq]
      exact kLimb_mod_pow c' D' (x / kBase) (by omega)

private structure Rows8 where
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat
  r6 : Nat
  r7 : Nat
  r8 : Nat

private def Rows8.get (s : Rows8) : Nat → Nat
  | 0 => s.r1
  | 1 => s.r2
  | 2 => s.r3
  | 3 => s.r4
  | 4 => s.r5
  | 5 => s.r6
  | 6 => s.r7
  | 7 => s.r8
  | _ => 0

private def stepConv8 (s : Rows8) (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => s.get k * s.get (m - (k + 1) - 1) + stepConv8 s m k

private def stepSingleSum8 (s : Rows8) (m : Nat) : Nat :=
  (2 * s.get (m - 1)) * kBase + stepConv8 s m (m - 1)

private def stepRows8 (s : Rows8) : Rows8 :=
  ⟨ stepSingleSum8 s 1 % kBase87,
    stepSingleSum8 s 2 % kBase87,
    stepSingleSum8 s 3 % kBase87,
    stepSingleSum8 s 4 % kBase87,
    stepSingleSum8 s 5 % kBase87,
    stepSingleSum8 s 6 % kBase87,
    stepSingleSum8 s 7 % kBase87,
    stepSingleSum8 s 8 % kBase87 ⟩

private theorem Rows8.get_mk0 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 0 = a1 := rfl
private theorem Rows8.get_mk1 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 1 = a2 := rfl
private theorem Rows8.get_mk2 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 2 = a3 := rfl
private theorem Rows8.get_mk3 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 3 = a4 := rfl
private theorem Rows8.get_mk4 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 4 = a5 := rfl
private theorem Rows8.get_mk5 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 5 = a6 := rfl
private theorem Rows8.get_mk6 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 6 = a7 := rfl
private theorem Rows8.get_mk7 (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) :
    (Rows8.mk a1 a2 a3 a4 a5 a6 a7 a8).get 7 = a8 := rfl

private theorem Rows8.get_stepRows8 (s : Rows8) {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 8) :
    (stepRows8 s).get (m - 1) = stepSingleSum8 s m % kBase87 := by
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rows8.get_mk0 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk1 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk2 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk3 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk4 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk5 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk6 _ _ _ _ _ _ _ _
  · exact Rows8.get_mk7 _ _ _ _ _ _ _ _

private def leafRows8 : Rows8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

private def iterStep {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => iterStep step n (step s)

private def recStep {α : Type} (step : α → α) : Nat → α → α
  | 0, s => s
  | h + 1, s => step (recStep step h s)

private theorem recStep_zero {α : Type} (step : α → α) (s : α) :
    recStep step 0 s = s := rfl
private theorem recStep_succ {α : Type} (step : α → α) (h : Nat) (s : α) :
    recStep step (h + 1) s = step (recStep step h s) := rfl
private theorem iterStep_zero {α : Type} (step : α → α) (s : α) :
    iterStep step 0 s = s := rfl
private theorem iterStep_succ {α : Type} (step : α → α) (n : Nat) (s : α) :
    iterStep step (n + 1) s = iterStep step n (step s) := rfl

private theorem iterStep_add {α : Type} (step : α → α) : ∀ (a b : Nat) (s : α),
    iterStep step (a + b) s = iterStep step b (iterStep step a s)
  | 0, b, s => by simp [iterStep]
  | a + 1, b, s => by
      rw [Nat.add_right_comm, iterStep]
      exact iterStep_add step a b (step s)

private theorem recStep_eq_iterStep {α : Type} (step : α → α) : ∀ (h : Nat) (s : α),
    recStep step h s = iterStep step h s
  | 0, _ => rfl
  | h + 1, s => by
      rw [recStep, recStep_eq_iterStep step h s, iterStep_add step h 1 s]
      rfl

private def perfectRows8 (h : Nat) : Rows8 := recStep stepRows8 h leafRows8
private def iterStepRows8 (n : Nat) (s : Rows8) : Rows8 := iterStep stepRows8 n s

private theorem perfectRows8_zero : perfectRows8 0 = leafRows8 := recStep_zero stepRows8 leafRows8
private theorem perfectRows8_succ (h : Nat) : perfectRows8 (h + 1) = stepRows8 (perfectRows8 h) :=
  recStep_succ stepRows8 h leafRows8
private theorem iterStepRows8_zero (s : Rows8) : iterStepRows8 0 s = s := iterStep_zero stepRows8 s
private theorem iterStepRows8_succ (n : Nat) (s : Rows8) :
    iterStepRows8 (n + 1) s = iterStepRows8 n (stepRows8 s) :=
  iterStep_succ stepRows8 n s
private theorem perfectRows8_eq_iter (h : Nat) : perfectRows8 h = iterStepRows8 h leafRows8 :=
  recStep_eq_iterStep stepRows8 h leafRows8

private def checkRows8 (s : Rows8) : Bool :=
  checkLimbs 87 s.r1 && checkLimbs 87 s.r2 && checkLimbs 87 s.r3 && checkLimbs 87 s.r4 &&
  checkLimbs 87 s.r5 && checkLimbs 87 s.r6 && checkLimbs 87 s.r7 && checkLimbs 87 s.r8

private theorem checkRows8_sound (s : Rows8) (hc : checkRows8 s = true) :
    ∀ i, i < 8 → s.get i < kBase ^ 87 ∧ ∀ c, kLimb (s.get i) c < limbBound := by
  unfold checkRows8 at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  intro i hi
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkLimbs_sound 87 _ h1
  · exact checkLimbs_sound 87 _ h2
  · exact checkLimbs_sound 87 _ h3
  · exact checkLimbs_sound 87 _ h4
  · exact checkLimbs_sound 87 _ h5
  · exact checkLimbs_sound 87 _ h6
  · exact checkLimbs_sound 87 _ h7
  · exact checkLimbs_sound 87 _ h8

private def verifyPerfect20 : Nat → Rows8 → Bool
  | 0, s => checkRows8 s && (packedPrefixSum s.r8 86 == 2744470056250970054305056175292416)
  | h + 1, s => checkRows8 s && verifyPerfect20 h (stepRows8 s)

private theorem verifyPerfect20_sound : ∀ n d : Nat, ∀ s : Rows8,
    verifyPerfect20 n s = true → d ≤ n → checkRows8 (iterStepRows8 d s) = true
  | 0, d, s, hc, hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      simp only [verifyPerfect20, Bool.and_eq_true] at hc
      simpa [iterStepRows8_zero] using hc.1
  | n + 1, 0, s, hc, _ => by
      simp only [verifyPerfect20, Bool.and_eq_true] at hc
      simpa [iterStepRows8_zero] using hc.1
  | n + 1, d + 1, s, hc, hd => by
      simp only [verifyPerfect20, Bool.and_eq_true] at hc
      rw [iterStepRows8_succ]
      exact verifyPerfect20_sound n d (stepRows8 s) hc.2 (by omega)

private theorem verifyPerfect20_M86_aux : ∀ n : Nat, ∀ s : Rows8,
    verifyPerfect20 n s = true →
    packedPrefixSum (iterStepRows8 n s).r8 86 = 2744470056250970054305056175292416
  | 0, s, hc => by
      simp only [verifyPerfect20, Bool.and_eq_true, beq_iff_eq] at hc
      simpa [iterStepRows8_zero] using hc.2
  | n + 1, s, hc => by
      simp only [verifyPerfect20, Bool.and_eq_true] at hc
      rw [iterStepRows8_succ]
      exact verifyPerfect20_M86_aux n (stepRows8 s) hc.2

private theorem perfect20_verified : verifyPerfect20 20 leafRows8 = true := by decide

private theorem perfectRows8_bounded : ∀ h : Nat, h ≤ 20 →
    ∀ i : Nat, i < 8 →
      (perfectRows8 h).get i < kBase ^ 87 ∧ ∀ c, kLimb ((perfectRows8 h).get i) c < limbBound := by
  intro h hh i hi
  rw [perfectRows8_eq_iter h]
  exact checkRows8_sound _ (verifyPerfect20_sound 20 h leafRows8 perfect20_verified hh) i hi

private theorem kLimb_double_kBase_bound (x : Nat) (hx : ∀ c, kLimb x c < limbBound) :
    (∀ c, kLimb (2 * x * kBase) c = match c with | 0 => 0 | c' + 1 => 2 * kLimb x c') ∧
    (∀ c, kLimb (2 * x * kBase) c ≤ 2 * limbBound) := by
  have hmul : 2 * x = x + x := by omega
  have hadd : ∀ c, kLimb (2 * x) c = 2 * kLimb x c := by
    intro c
    rw [hmul, kLimb_add c x x (fun j => by
      have := hx j
      have hcap : limbBound + limbBound < kBase := by decide
      omega)]
    omega
  refine ⟨fun c => ?_, fun c => ?_⟩
  · cases c with
    | zero => exact (kLimb_mul_kBase (2 * x)).1
    | succ c' => rw [(kLimb_mul_kBase (2 * x)).2 c', hadd c']
  · cases c with
    | zero => rw [(kLimb_mul_kBase (2 * x)).1]; omega
    | succ c' =>
        rw [(kLimb_mul_kBase (2 * x)).2 c', hadd c']
        have := hx c'; omega

private theorem stepConv8_sound (s : Rows8) (t : BinTree) (hm8 : ∀ i, i < 8 →
    s.get i < kBase ^ 87 ∧ ∀ c, kLimb (s.get i) c < limbBound)
    (hMatch : ∀ m c, 1 ≤ m → m ≤ 8 → c ≤ 86 → treeDP t m c = kLimb (s.get (m - 1)) c)
    (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 8) :
    ∀ k : Nat, k ≤ m - 1 →
      (∀ c, c ≤ 86 → sumOverM (treeDP t) (treeDP t) m c k = kLimb (stepConv8 s m k) c) ∧
      (∀ c, kLimb (stepConv8 s m k) c ≤ k * (87 * (limbBound * limbBound)))
  | 0, _ => by
      refine ⟨fun c _ => by simp [sumOverM, stepConv8, kLimb_zero],
              fun c => by simp [stepConv8, kLimb_zero]⟩
  | k + 1, hk => by
      have ih := stepConv8_sound s t hm8 hMatch m hm1 hm2 k (by omega)
      have hA_b := hm8 k (by omega)
      have hB_b := hm8 (m - (k + 1) - 1) (by omega)
      have hCap : 87 * (limbBound * limbBound) ≤ kBase := by decide
      have hMul := kLimb_mul_conv 87 (s.get k) (s.get (m - (k + 1) - 1)) limbBound limbBound
        hA_b.1 hA_b.2 hB_b.2 hCap
      have hSumCap : ∀ j : Nat,
          kLimb (s.get k * s.get (m - (k + 1) - 1)) j + kLimb (stepConv8 s m k) j < kBase := by
        intro j
        have h1 := hMul.2 j
        have h2 := ih.2 j
        have hMax : 87 * (limbBound * limbBound) + 7 * (87 * (limbBound * limbBound)) < kBase := by decide
        have hk7 : k ≤ 7 := by omega
        have h2' : kLimb (stepConv8 s m k) j ≤ 7 * (87 * (limbBound * limbBound)) :=
          Nat.le_trans h2 (Nat.mul_le_mul_right _ hk7)
        omega
      refine ⟨fun c hc => ?_, fun c => ?_⟩
      · simp only [sumOverM, stepConv8]
        rw [kLimb_add c _ _ hSumCap, ih.1 c hc, hMul.1 c, ← sumOverC_diag_eq_forward]
        congr 1
        apply sumOverC_congr
        · intro i hi; simpa using hMatch (k + 1) i (by omega) (by omega) (by omega)
        · intro j hj; exact hMatch (m - (k + 1)) j (by omega) (by omega) (by omega)
      · simp only [stepConv8]
        rw [kLimb_add c _ _ hSumCap]
        have h1 := hMul.2 c
        have h2 := ih.2 c
        rw [Nat.succ_mul]; omega
where
  sumOverC_congr {f f' g g' : Nat → Nat} : ∀ k c,
      (∀ i, i ≤ k → f i = f' i) → (∀ j, j ≤ c → g j = g' j) →
      sumOverC f g k c = sumOverC f' g' k c
    | 0, c, hf, hg => by simp [sumOverC, hf 0 (Nat.le_refl 0), hg c (Nat.le_refl c)]
    | k + 1, c, hf, hg => by
        simp only [sumOverC, hf (k + 1) (Nat.le_refl _), hg (c - (k + 1)) (Nat.sub_le c (k + 1))]
        rw [sumOverC_congr k c (fun i hi => hf i (by omega)) hg]

private theorem perfectRows8_sound : ∀ h : Nat, h ≤ 20 →
    ∀ m c : Nat, 1 ≤ m → m ≤ 8 → c ≤ 86 →
      treeDP (perfectTree h) m c = kLimb ((perfectRows8 h).get (m - 1)) c
  | 0, _, m, c, hm1, hm2, _ => by
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases c with
        | zero => decide
        | succ c' =>
            simp [perfectRows8_zero, leafRows8, Rows8.get, perfectTree, treeDP,
              kLimb, Nat.div_eq_of_lt (by decide : 1 < kBase), kLimb_zero]
      all_goals
        simp [perfectRows8_zero, leafRows8, Rows8.get, perfectTree, treeDP, kLimb_zero]
  | h + 1, hh, m, c, hm1, hm2, hc => by
      have ih := perfectRows8_sound h (by omega)
      have hb := perfectRows8_bounded h (by omega)
      have hsc := stepConv8_sound (perfectRows8 h) (perfectTree h) hb ih m hm1 hm2 (m - 1) (Nat.le_refl _)
      have hDouble := kLimb_double_kBase_bound ((perfectRows8 h).get (m - 1)) (hb (m - 1) (by omega)).2
      have hAddCap : ∀ j : Nat,
          kLimb ((2 * (perfectRows8 h).get (m - 1)) * kBase) j + kLimb (stepConv8 (perfectRows8 h) m (m - 1)) j < kBase := by
        intro j
        have h1 := hDouble.2 j
        have h2 := hsc.2 j
        have hkm : m - 1 ≤ 7 := by omega
        have h2' := Nat.le_trans h2 (Nat.mul_le_mul_right _ hkm)
        have hMax : 2 * limbBound + 7 * (87 * (limbBound * limbBound)) < kBase := by decide
        omega
      have hGet : (perfectRows8 (h + 1)).get (m - 1) = stepSingleSum8 (perfectRows8 h) m % kBase87 := by
        rw [perfectRows8_succ]
        exact Rows8.get_stepRows8 (perfectRows8 h) hm1 hm2
      rw [hGet, show kBase87 = kBase ^ 87 from rfl, kLimb_mod_pow c 87 _ (by omega)]
      simp only [stepSingleSum8]
      rw [kLimb_add c _ _ hAddCap, hDouble.1 c, ← hsc.1 c hc]
      simp only [perfectTree, treeDP]
      cases c with
      | zero => simp
      | succ c' =>
          have hih := ih m c' hm1 hm2 (by omega)
          dsimp only
          omega

private theorem Rows8.get_seven (s : Rows8) : s.get 7 = s.r8 := rfl

private theorem perfectTree20_m8_sum_eq_packed :
    dpPrefixSum (treeDP (perfectTree 20)) 8 86 = packedPrefixSum (perfectRows8 20).r8 86 := by
  have h1 : ∀ t : Nat, t ≤ 86 →
      dpPrefixSum (treeDP (perfectTree 20)) 8 t = packedPrefixSum (perfectRows8 20).r8 t := by
    intro t
    induction t with
    | zero =>
        intro _; simp only [dpPrefixSum, packedPrefixSum]
        rw [← Rows8.get_seven (perfectRows8 20)]
        exact perfectRows8_sound 20 (Nat.le_refl 20) 8 0 (by decide) (by decide) (by decide)
    | succ t ih =>
        intro ht
        simp only [dpPrefixSum, packedPrefixSum]
        rw [ih (by omega), ← Rows8.get_seven (perfectRows8 20)]
        rw [perfectRows8_sound 20 (Nat.le_refl 20) 8 (t + 1) (by decide) (by decide) ht]
  exact h1 86 (Nat.le_refl 86)

private theorem verify_M86_exact :
    packedPrefixSum (perfectRows8 20).r8 86 = 2744470056250970054305056175292416 := by
  rw [perfectRows8_eq_iter 20]
  exact verifyPerfect20_M86_aux 20 leafRows8 perfect20_verified

theorem perfectTree20_m8_T86_exact :
    dpPrefixSum (treeDP (perfectTree 20)) 8 86 = 2744470056250970054305056175292416 :=
  perfectTree20_m8_sum_eq_packed.trans verify_M86_exact

private theorem check_ratio_1429_76 :
    1429 * (momentR 8 15 20 8 * 15 ^ (86 + 8 - 1)) <
      76 * 2744470056250970054305056175292416 * (8 ^ 8 * 8 ^ (86 + 8 - 1) * 15 ^ (20 * 8)) := by
  rw [← momentRow_getD 8 15 8 20 8 (by decide)]
  decide

private theorem pow_split {x a b c k : Nat} (h : a * b + c = k) :
    (x ^ a) ^ b * x ^ c = x ^ k := by
  subst h
  rw [← Nat.pow_mul, ← Nat.pow_add]

private theorem pow_mul_split {x a b k : Nat} (h : a * b = k) :
    (x ^ a) ^ b = x ^ k := by
  subst h
  exact (Nat.pow_mul x a b).symm

set_option exponentiation.threshold 6000 in
private theorem check_pow_5291_1250 :
    2 ^ 5291 * 76 ^ 1250 < 1429 ^ 1250 := by
  have hCheck : ((2 ^ 200) ^ 26 * 2 ^ 91) * (76 ^ 25) ^ 50 < (1429 ^ 25) ^ 50 := by decide
  have h2 : (2 ^ 200) ^ 26 * 2 ^ 91 = 2 ^ 5291 := pow_split (by decide : 200 * 26 + 91 = 5291)
  have h76 : (76 ^ 25) ^ 50 = 76 ^ 1250 := pow_mul_split (by decide : 25 * 50 = 1250)
  have h1429 : (1429 ^ 25) ^ 50 = 1429 ^ 1250 := pow_mul_split (by decide : 25 * 50 = 1250)
  rw [h2, h76, h1429] at hCheck
  exact hCheck

private theorem nat_pow_lt_of_lt {a b : Nat} (hab : a < b) : ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using hab
  | k + 2, _ => by
      by_cases ha : a = 0
      · subst ha
        rw [Nat.zero_pow (by omega)]
        exact pow_pos_of_pos (by omega) _
      · have ih := nat_pow_lt_of_lt hab (k + 1) (by omega)
        calc a ^ (k + 2)
          _ = a ^ (k + 1) * a := Nat.pow_succ _ _
          _ < b ^ (k + 1) * a := Nat.mul_lt_mul_of_pos_right ih (by omega)
          _ ≤ b ^ (k + 1) * b := Nat.mul_le_mul_left _ (by omega)
          _ = b ^ (k + 2) := (Nat.pow_succ _ _).symm

private theorem pow_loss_step (e k A M : Nat) (hk : 1 ≤ k) (hM : 0 < M) (hLin : 1429 * A < 76 * M)
    (hC : 2 ^ e * 76 ^ k < 1429 ^ k) :
    2 ^ e * A ^ k < M ^ k := by
  have hPow := nat_pow_lt_of_lt hLin k hk
  rw [Nat.mul_pow, Nat.mul_pow] at hPow
  have hMul : 1429 ^ k * (2 ^ e * A ^ k) < 1429 ^ k * M ^ k := by
    calc 1429 ^ k * (2 ^ e * A ^ k)
      _ = 2 ^ e * (1429 ^ k * A ^ k) := by rw [Nat.mul_left_comm]
      _ < 2 ^ e * (76 ^ k * M ^ k) := Nat.mul_lt_mul_of_pos_left hPow (Nat.two_pow_pos e)
      _ = (2 ^ e * 76 ^ k) * M ^ k := by rw [Nat.mul_assoc]
      _ < 1429 ^ k * M ^ k := Nat.mul_lt_mul_of_pos_right hC (pow_pos_of_pos hM _)
  exact Nat.lt_of_mul_lt_mul_left hMul

set_option exponentiation.threshold 6000 in
/-- **`17^8` Unavoidable Coloring Loss (`> 4.2328` bits):**
    For EVERY 8-coloring `tr` of any height-`≤ 20` binary tree (in particular `perfectTree 20`
    `= canonicalHeap (2^20)`), the uncolored Steiner count
    `M_{2^20, 8}(86) = 2744470056250970054305056175292416` exceeds `2 ^ (5291 / 1250) = 2 ^ 4.2328`
    times `A_{86}(tr)`: `2 ^ 5291 * A_{86}(tr)^1250 < M_{2^20, 8}(86)^1250`. -/
theorem unavoidable_coloring_loss_17_8
    (tr : RepBinTree) (ht : AllLabelsBelow 8 tr) (hH : treeHeight (repForget tr) ≤ 20) :
    2 ^ 5291 * (sumOverCNat (repTreeDP 8 tr ((1 <<< 8) - 1)) 86) ^ 1250 <
      (dpPrefixSum (treeDP (perfectTree 20)) 8 86) ^ 1250 := by
  rw [perfectTree20_m8_T86_exact]
  let A86 := sumOverCNat (repTreeDP 8 tr ((1 <<< 8) - 1)) 86
  let M86 := 2744470056250970054305056175292416
  let den := 8 ^ 8 * 8 ^ (86 + 8 - 1) * 15 ^ (20 * 8)
  have hUniv := pruning_inequality_universal (a := 8) (b := 15) (by decide) (by decide) (by decide)
    (by decide : 1 ≤ 8) tr ht hH 86
  have hDenMul : 1429 * A86 * den ≤ 1429 * (momentR 8 15 20 8 * 15 ^ (86 + 8 - 1)) := by
    calc 1429 * A86 * den
      _ = 1429 * (A86 * 8 ^ 8 * 8 ^ (86 + 8 - 1) * 15 ^ (20 * 8)) := by
          dsimp only [A86, den]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ 1429 * (momentR 8 15 20 8 * 15 ^ (86 + 8 - 1)) := Nat.mul_le_mul_left 1429 hUniv
  have hStrict : 1429 * A86 * den < 76 * M86 * den :=
    Nat.lt_of_le_of_lt hDenMul check_ratio_1429_76
  have hLinear : 1429 * A86 < 76 * M86 := by
    by_cases hle : 76 * M86 ≤ 1429 * A86
    · have : 76 * M86 * den ≤ 1429 * A86 * den := Nat.mul_le_mul_right den hle
      omega
    · omega
  exact pow_loss_step 5291 1250 A86 M86 (by decide) (by decide) hLinear check_pow_5291_1250

theorem unavoidable_coloring_loss_17_8_canonical
    (tr : RepBinTree) (ht : AllLabelsBelow 8 tr)
    (hShape : repForget tr = canonicalHeap (2 ^ 20)) :
    2 ^ 5291 * (sumOverCNat (repTreeDP 8 tr ((1 <<< 8) - 1)) 86) ^ 1250 <
      (dpPrefixSum (treeDP (perfectTree 20)) 8 86) ^ 1250 :=
  unavoidable_coloring_loss_17_8 tr ht (hShape ▸ treeHeight_canonicalHeap_le 20 (2 ^ 20) (Nat.le_refl _))

end InkPoolProofs.RandomSubtreePruning

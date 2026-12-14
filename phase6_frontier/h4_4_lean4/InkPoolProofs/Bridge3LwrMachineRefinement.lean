/-
  InkPool / Aliquot Phase 6 — Track H4.4 Implementation Bridge 3
  Module: InkPoolProofs.Bridge3LwrMachineRefinement

  Machine-checked signed fixed-width `i32`/`u32` and `i64` overflow-free refinement of
  `Aliquot-LWR-v5` (`aliquot_lwr_v5.rs`) & `Aliquot-v6-Dual-Cat1` (`aliquot_lwr_v6.rs`),
  connecting concrete two's-complement machine-word arithmetic directly to the abstract
  `ℤ` / `ℤ_{4q}` `DFR = 0` theorem `AliquotZeroDFR.aliquot_lwr_end_to_end_exact_dfr_zero`.

  Verified parameters (`n = 944, q = 2^17 = 131072, p = 2^14 = 16384, s = 8, p_v = 2^8 = 256,
  H₁ = 299, H₂ = 87, H₃ = 25 ⟹ ‖s‖₁, ‖r‖₁ ≤ 548`):
  - Every partial prefix sum of `A·S` and `R·A` stays in `[-71,826,908, +71,826,908] ⊂ i32 ⊂ i64`;
  - Every `axpy4_i32_row` 4-row micro-sum stays in `[-71,826,908, +71,826,908] ⊂ i32 ⊂ i64`;
  - Every partial prefix sum of `R·B` and `U·S` stays in `[-8,977,884, +8,977,884] ⊂ i32 ⊂ i64`;
  - Every centered midpoint value `16·(R·B) + 7·c_r` and `16·(U·S) + 7·c_s` stays in
    `[-143,649,980, +143,649,980] ⊂ i32 ⊂ i64` (`> 14.9×` `i32` headroom);
  - Every two's-complement bitmask/shift (`((acc as u32) & mask) >> shift`,
    `(2048*V + 1023).wrapping_sub(2*u_2q) & 0x7FFFF`) refines Euclidean `Int.emod` / `Int.ediv`
    identically, discharging `DFR = 0` at the concrete `Int32`/`UInt32` and `Int64` level!
-/

import InkPoolProofs.AliquotZeroDFR

namespace InkPoolProofs.Bridge3LwrMachineRefinement

open InkPoolProofs.AliquotZeroDFR

/-! ### 1. Signed `i32` / `i64` & Unsigned `u32` Range Predicates and Exact Lifting Lemmas -/

/-- Exact signed 32-bit two's-complement range `[-2^31, 2^31 - 1]`. -/
def InI32Range (x : Int) : Prop :=
  -2147483648 ≤ x ∧ x ≤ 2147483647

/-- Exact signed 64-bit two's-complement range `[-2^63, 2^63 - 1]`. -/
def InI64Range (x : Int) : Prop :=
  -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807

/-- Exact unsigned 32-bit range `[0, 2^32 - 1]`. -/
def InU32Range (x : Int) : Prop :=
  0 ≤ x ∧ x ≤ 4294967295

theorem inI64Range_of_inI32Range {x : Int} (h : InI32Range x) : InI64Range x := by
  unfold InI32Range at h
  unfold InI64Range
  omega

theorem int_abs_bounds (x : Int) : -Int.ofNat x.natAbs ≤ x ∧ x ≤ Int.ofNat x.natAbs := by
  cases x with
  | ofNat n => simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
  | negSucc n => simp only [Int.ofNat_eq_natCast, Int.natAbs_negSucc]; omega

theorem int32_ofInt_toInt {x : Int} (hx : InI32Range x) : (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt]
  unfold InI32Range at hx
  have hsz : Int32.size = 4294967296 := rfl
  rw [hsz]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int32_add_no_overflow (a b : Int32) (h : InI32Range (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]
  unfold InI32Range at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int32_mul_no_overflow (a b : Int32) (h : InI32Range (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int32.toInt_mul]
  unfold InI32Range at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int64_ofInt_toInt {x : Int} (hx : InI64Range x) : (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  unfold InI64Range at hx
  have hsz : Int64.size = 18446744073709551616 := rfl
  rw [hsz]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int64_add_no_overflow (a b : Int64) (h : InI64Range (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  unfold InI64Range at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int64_sub_no_overflow (a b : Int64) (h : InI64Range (a.toInt - b.toInt)) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  unfold InI64Range at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int64_mul_no_overflow (a b : Int64) (h : InI64Range (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]
  unfold InI64Range at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int32_toUInt32_toNat_eq_emod (x : Int32) :
    (x.toUInt32.toNat : Int) = x.toInt % (4294967296 : Int) := by
  have h1 : x.toInt = ((x.toBitVec.toNat : Int)).bmod (2 ^ 32) := by
    rw [← Int32.toInt_toBitVec, BitVec.toInt_eq_toNat_bmod]
  have h2 : x.toUInt32.toNat = x.toBitVec.toNat := by
    have hbv : x.toUInt32.toBitVec = x.toBitVec := Int32.toBitVec_toUInt32 x
    exact congrArg BitVec.toNat hbv
  have hlt : x.toUInt32.toNat < 4294967296 := x.toUInt32.toBitVec.isLt
  rw [h1, ← h2]
  have hbm : ((x.toUInt32.toNat : Int)).bmod (2 ^ 32) % ((2 ^ 32 : Nat) : Int) =
      (x.toUInt32.toNat : Int) % ((2 ^ 32 : Nat) : Int) := Int.bmod_emod
  have hpow : ((2 ^ 32 : Nat) : Int) = (4294967296 : Int) := rfl
  rw [← hpow, hbm, hpow]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)).symm

/-- Exact two's-complement bitmask equivalence for `((x as u32) & (2^k - 1))`:
    for ANY `x : Int32` (positive OR negative!) and ANY `k ≤ 32`,
    `((x.toUInt32 &&& UInt32.ofNat (2^k - 1)).toNat : Int) = x.toInt % (2^k : Int)`!
    Directly justifies `((acc as u32) & q_mask)` (`k = 17`) and `((w as u32) & mask_2q)` (`k = 18`). -/
theorem int32_toUInt32_and_mask_eq_emod (x : Int32) (k : Nat) (hk : k ≤ 32) :
    ((x.toUInt32 &&& UInt32.ofNat (2 ^ k - 1)).toNat : Int) = x.toInt % ((2 ^ k : Nat) : Int) := by
  have hpow_le : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hmask_lt : 2 ^ k - 1 < 2 ^ 32 := by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  rw [UInt32.toNat_and]
  have hof : (UInt32.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    change (2 ^ k - 1) % 2 ^ 32 = 2 ^ k - 1
    exact Nat.mod_eq_of_lt hmask_lt
  rw [hof, Nat.and_two_pow_sub_one_eq_mod]
  have hu : (x.toUInt32.toNat : Int) = x.toInt % (4294967296 : Int) :=
    int32_toUInt32_toNat_eq_emod x
  have hdvd : ((2 ^ k : Nat) : Int) ∣ (4294967296 : Int) := by
    have hnat : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
    exact Int.ofNat_dvd.mpr hnat
  have hmod_nat : ((x.toUInt32.toNat % 2 ^ k : Nat) : Int) =
      (x.toUInt32.toNat : Int) % ((2 ^ k : Nat) : Int) := Int.natCast_emod _ _
  rw [hmod_nat, hu, Int.emod_emod_of_dvd _ hdvd]

/-- Exact unsigned wrapping-subtraction + power-of-two mask equivalence:
    for ANY `a b : UInt32` and ANY `k ≤ 32`,
    `(((a - b) &&& UInt32.ofNat (2^k - 1)).toNat : Int) = ((a.toNat : Int) - (b.toNat : Int)) % (2^k : Int)`.
    Directly justifies `(2 * s_v * v + (s_v - 1)).wrapping_sub(2 * u_2q) & mask_4q` (`k = 19`)! -/
theorem uint32_sub_and_mask_eq_emod (a b : UInt32) (k : Nat) (hk : k ≤ 32) :
    (((a - b) &&& UInt32.ofNat (2 ^ k - 1)).toNat : Int) =
      ((a.toNat : Int) - (b.toNat : Int)) % ((2 ^ k : Nat) : Int) := by
  have hpow_le : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hmask_lt : 2 ^ k - 1 < 2 ^ 32 := by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  rw [UInt32.toNat_and]
  have hof : (UInt32.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    change (2 ^ k - 1) % 2 ^ 32 = 2 ^ k - 1
    exact Nat.mod_eq_of_lt hmask_lt
  rw [hof, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_sub]
  have hdvd_nat : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  have hmod_mod : (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 % 2 ^ k =
      (2 ^ 32 - b.toNat + a.toNat) % 2 ^ k := Nat.mod_mod_of_dvd _ hdvd_nat
  rw [hmod_mod]
  have hb_lt : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  have hdvd_int : ((2 ^ k : Nat) : Int) ∣ ((2 ^ 32 : Nat) : Int) := Int.ofNat_dvd.mpr hdvd_nat
  have hcast : (((2 ^ 32 - b.toNat + a.toNat) % 2 ^ k : Nat) : Int) =
      (((2 ^ 32 : Nat) : Int) + ((a.toNat : Int) - (b.toNat : Int))) % ((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_emod]
    congr 1
    omega
  rw [hcast]
  rcases hdvd_int with ⟨q, hq⟩
  rw [hq, Int.add_comm, Int.add_mul_emod_self_left]

/-- Exact `u32 as i32` conversion lemma (`aliquot_lwr_v5.rs:574,625`, `aliquot_lwr_v6.rs:575,633`):
    whenever `x : UInt32` satisfies `x.toNat ≤ 2^31 - 1`, `x.toInt32.toInt = x.toNat`. -/
theorem uint32_toInt32_toInt_of_le (x : UInt32) (hx : x.toNat ≤ 2147483647) :
    x.toInt32.toInt = (x.toNat : Int) := by
  rw [← Int32.toInt_toBitVec, UInt32.toBitVec_toInt32, BitVec.toInt_eq_toNat_bmod]
  change ((x.toNat : Int)).bmod (2 ^ 32) = (x.toNat : Int)
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem int64_toBitVec_toNat_eq_emod (x : Int64) :
    (x.toBitVec.toNat : Int) = x.toInt % ((2 ^ 64 : Nat) : Int) := by
  have h1 : x.toInt = ((x.toBitVec.toNat : Int)).bmod (2 ^ 64) := by
    rw [← Int64.toInt_toBitVec, BitVec.toInt_eq_toNat_bmod]
  have hlt : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [h1, Int.bmod_emod]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)).symm

/-- Exact signed `Int64` two's-complement bitmask equivalence (`axis5b_kem_design.py:491,507,514,537,542`):
    for ANY `x : Int64` (positive OR negative!) and ANY `k ≤ 62`,
    `(x &&& Int64.ofInt (2^k - 1)).toInt = x.toInt % (2^k : Int)`! -/
theorem int64_and_mask_eq_emod (x : Int64) (k : Nat) (hk : k ≤ 62) :
    (x &&& Int64.ofInt ((2 ^ k - 1 : Nat) : Int)).toInt = x.toInt % ((2 ^ k : Nat) : Int) := by
  have hpow_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hk
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_and, BitVec.toInt_and]
  have hm_nat : (Int64.ofInt ((2 ^ k - 1 : Nat) : Int)).toBitVec.toNat = 2 ^ k - 1 := by
    rw [Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
    have hmod : ((2 ^ k - 1 : Nat) : Int) % ((2 ^ 64 : Nat) : Int) = ((2 ^ k - 1 : Nat) : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    rw [hmod]
    exact Int.toNat_natCast (2 ^ k - 1)
  rw [hm_nat, Nat.and_two_pow_sub_one_eq_mod]
  have hlt_mod : x.toBitVec.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.natCast_emod, int64_toBitVec_toNat_eq_emod]
  have hdvd : ((2 ^ k : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
  exact Int.emod_emod_of_dvd _ hdvd

/-- Exact signed `Int64` arithmetic right-shift refinement (`axis5b_kem_design.py:494,508,521,547`):
    for ANY non-negative `x : Int64` (`0 ≤ x.toInt`) and ANY shift `s < 64`,
    `(x >>> Int64.ofInt s).toInt = x.toInt / (2^s : Int)`! -/
theorem int64_nonneg_shiftRight_eq_ediv (x : Int64) (_hx : 0 ≤ x.toInt) (s : Nat) (hs : s < 64) :
    (x >>> Int64.ofInt (s : Int)).toInt = x.toInt / ((2 ^ s : Nat) : Int) := by
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.toInt_sshiftRight',
      Int64.toInt_toBitVec]
  have hs_nat : ((Int64.ofInt (s : Int)).toBitVec.smod (64 : BitVec 64)).toNat = s := by
    rw [Int64.toBitVec_ofInt, BitVec.toNat_smod]
    have htoNat : (BitVec.ofInt 64 (s : Int)).toNat = s := by
      rw [BitVec.toNat_ofInt]
      have hmod : (s : Int) % ((2 ^ 64 : Nat) : Int) = (s : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      exact Int.toNat_natCast s
    have hmsb_s : (BitVec.ofInt 64 (s : Int)).msb = false := by
      rw [BitVec.msb_eq_decide, htoNat]
      have : ¬ (2 ^ (64 - 1) ≤ s) := by omega
      simp [this]
    have hmsb_64 : (64 : BitVec 64).msb = false := by decide
    rw [hmsb_s, hmsb_64]
    change ((BitVec.ofInt 64 (s : Int)) % (64 : BitVec 64)).toNat = s
    rw [BitVec.toNat_umod, htoNat]
    have h64 : (64 : BitVec 64).toNat = 64 := by decide
    rw [h64]
    exact Nat.mod_eq_of_lt hs
  rw [hs_nat, Int.shiftRight_eq_div_pow]

/-- Left-folded `Int32` prefix coordinate sum matching Rust's `for k in 0..n { c = c.wrapping_add(v[k]); }`. -/
def prefixSumI32 {n : Nat} (v : Fin n → Int32) : (t : Nat) → t ≤ n → Int32
  | 0, _ => Int32.ofInt 0
  | t + 1, ht => prefixSumI32 v t (by omega) + v ⟨t, by omega⟩

/-- Exact `Int` prefix sum `∑_{k < t} v_k`. -/
def prefixSum : {n : Nat} → (Fin n → Int) → Nat → Int
  | _, _, 0 => 0
  | 0, _, _ + 1 => 0
  | _ + 1, v, t + 1 => v ⟨0, Nat.zero_lt_succ _⟩ + prefixSum (fun k => v k.succ) t

/-! ### 2. Prefix Partial-Sum Overflow Freedom for `i32`, `i64`, and `axpy4_i32_row` -/

/-- Exact fixed-width `Int32` sequential dot product (left-to-right loop `k = 0..n-1` matching Rust). -/
def vecDotI32 : {n : Nat} → (Fin n → Int32) → (Fin n → Int32) → Int32
  | 0, _, _ => Int32.ofInt 0
  | _ + 1, u, v =>
      u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ +
        vecDotI32 (fun k => u k.succ) (fun k => v k.succ)

/-- Exact fixed-width `Int32` coordinate sum. -/
def vecSumI32 : {n : Nat} → (Fin n → Int32) → Int32
  | 0, _ => Int32.ofInt 0
  | _ + 1, u => u ⟨0, Nat.zero_lt_succ _⟩ + vecSumI32 (fun k => u k.succ)

/-- Exact fixed-width `Int64` sequential dot product. -/
def vecDotI64 : {n : Nat} → (Fin n → Int64) → (Fin n → Int64) → Int64
  | 0, _, _ => Int64.ofInt 0
  | _ + 1, u, v =>
      u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ +
        vecDotI64 (fun k => u k.succ) (fun k => v k.succ)

/-- Exact fixed-width `Int64` coordinate sum. -/
def vecSumI64 : {n : Nat} → (Fin n → Int64) → Int64
  | 0, _ => Int64.ofInt 0
  | _ + 1, u => u ⟨0, Nat.zero_lt_succ _⟩ + vecSumI64 (fun k => u k.succ)

/-- Exact `Int` prefix sum over the first `t ≤ n` coordinates of a dot product (modeling loop step `t`). -/
def prefixDot : {n : Nat} → (Fin n → Int) → (Fin n → Int) → Nat → Int
  | _, _, _, 0 => 0
  | 0, _, _, _ + 1 => 0
  | _ + 1, u, v, t + 1 =>
      u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ +
        prefixDot (fun k => u k.succ) (fun k => v k.succ) t

/-- Exact `Int32` left-folded prefix accumulator matching Rust's `for k in 0..n { acc += u[k] * v[k]; }`. -/
def prefixDotI32 {n : Nat} (u v : Fin n → Int32) : (t : Nat) → t ≤ n → Int32
  | 0, _ => Int32.ofInt 0
  | t + 1, ht =>
      prefixDotI32 u v t (by omega) + u ⟨t, by omega⟩ * v ⟨t, by omega⟩

theorem abs_le_of_vecL1 : ∀ {n : Nat} (v : Fin n → Int) (k : Fin n),
    Int.ofNat (v k).natAbs ≤ vecL1 v
  | 0, _, k => Fin.elim0 k
  | _ + 1, v, ⟨0, _⟩ => by
      simp only [vecL1]
      have htail := vecL1_nonneg (fun j => v j.succ)
      omega
  | _ + 1, v, ⟨k + 1, hk⟩ => by
      simp only [vecL1]
      have h0 : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := Int.natCast_nonneg _
      have hrec : Int.ofNat (v ⟨k + 1, hk⟩).natAbs ≤ vecL1 (fun j => v j.succ) :=
        abs_le_of_vecL1 (fun j => v j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      omega

/-- Every masked subset sum `∑_{k : Fin n, mask k} u_k * v_k` (including EVERY prefix `0..t`,
    EVERY suffix `t..n`, and EVERY 4-term `axpy4_i32_row` block!) is bounded by `B * ‖v‖₁`. -/
theorem subset_dot_bound {n : Nat} (u v : Fin n → Int) (mask : Fin n → Bool) (B : Int)
    (hB : 0 ≤ B) (hu : ∀ k : Fin n, -B ≤ u k ∧ u k ≤ B) :
    -B * vecL1 v ≤ vecDot (fun k => if mask k then u k else 0) v ∧
    vecDot (fun k => if mask k then u k else 0) v ≤ B * vecL1 v := by
  apply holder_linf_l1_bound (fun k => if mask k then u k else 0) v B hB
  intro k
  cases mask k
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; exact hu k

theorem vecDot_prefix_eq_subset : ∀ {n : Nat} (u v : Fin n → Int) (t : Nat),
    prefixDot u v t = vecDot (fun k => if k.val < t then u k else 0) v
  | 0, _, _, 0 => rfl
  | 0, _, _, _ + 1 => rfl
  | _ + 1, u, v, 0 => by
      simp only [prefixDot, vecDot, Nat.not_lt_zero, ↓reduceIte, Int.zero_mul, Int.zero_add]
      exact (vecDot_zero_left (fun k => v k.succ)).symm
  | _ + 1, u, v, t + 1 => by
      simp only [prefixDot, vecDot]
      have h0 : (0 : Nat) < t + 1 := Nat.zero_lt_succ t
      simp only [h0, ↓reduceIte]
      congr 1
      rw [vecDot_prefix_eq_subset (fun k => u k.succ) (fun k => v k.succ) t]
      congr 1
      funext k
      by_cases hc : k.val < t
      · simp [hc]
      · simp [hc]

/-- **Prefix Partial-Sum Bound (`0 ≤ t ≤ n`):** Every partial sum `∑_{k < t} u_k v_k`
    is strictly bounded by `B * ‖v‖₁`. -/
theorem prefixDot_bound {n : Nat} (u v : Fin n → Int) (B : Int) (t : Nat)
    (hB : 0 ≤ B) (hu : ∀ k : Fin n, -B ≤ u k ∧ u k ≤ B) :
    -B * vecL1 v ≤ prefixDot u v t ∧ prefixDot u v t ≤ B * vecL1 v := by
  rw [vecDot_prefix_eq_subset]
  have h := subset_dot_bound u v (fun k => decide (k.val < t)) B hB hu
  simpa [decide_eq_true_eq] using h

theorem prefixDot_step {n : Nat} (u v : Fin n → Int) (t : Nat) (ht : t < n) :
    prefixDot u v (t + 1) = prefixDot u v t + u ⟨t, ht⟩ * v ⟨t, ht⟩ := by
  induction n generalizing t with
  | zero => omega
  | succ m ih =>
      cases t with
      | zero =>
          simp only [prefixDot, Int.zero_add, Int.add_zero]
      | succ t' =>
          simp only [prefixDot]
          have hih : prefixDot (fun k => u k.succ) (fun k => v k.succ) (t' + 1) =
              prefixDot (fun k => u k.succ) (fun k => v k.succ) t' + u ⟨t' + 1, ht⟩ * v ⟨t' + 1, ht⟩ :=
            ih (fun k => u k.succ) (fun k => v k.succ) t' (by omega)
          rw [hih]
          omega

theorem prefixDot_full : ∀ {n : Nat} (u v : Fin n → Int), prefixDot u v n = vecDot u v
  | 0, _, _ => rfl
  | _ + 1, u, v => by
      simp only [prefixDot, vecDot]
      rw [prefixDot_full (fun k => u k.succ) (fun k => v k.succ)]

/-- **Theorem (Zero-Overflow Sequential `Int32` Left-Fold Accumulation — Exact Rust Loop Refinement):**
    If `|u_k| ≤ B`, `‖v‖₁ ≤ H`, and `B * H ≤ 2,147,483,647` (with `B, H ≥ 0` and `B, H ≤ 2^31 - 1`),
    then EVERY single product `u_k * v_k` AND EVERY single running prefix sum `acc_t` (`0 ≤ t ≤ n`)
    stays strictly inside `[-B * H, +B * H] ⊆ InI32Range`, and the concrete left-folded `Int32` loop
    equals `vecDot u v` with **ZERO overflow**! -/
theorem prefixDotI32_no_overflow_and_eq {n : Nat} (u v : Fin n → Int) (B H : Int)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hB32 : B ≤ 2147483647) (hH32 : H ≤ 2147483647)
    (hBH : B * H ≤ 2147483647)
    (hu : ∀ k : Fin n, -B ≤ u k ∧ u k ≤ B)
    (hv : vecL1 v ≤ H) :
    (∀ (t : Nat) (ht : t ≤ n),
      InI32Range (prefixDot u v t) ∧
      (prefixDotI32 (fun k => Int32.ofInt (u k)) (fun k => Int32.ofInt (v k)) t ht).toInt =
        prefixDot u v t) ∧
    (prefixDotI32 (fun k => Int32.ofInt (u k)) (fun k => Int32.ofInt (v k)) n (Nat.le_refl n)).toInt =
      vecDot u v := by
  have hBH_v : B * vecL1 v ≤ B * H := Int.mul_le_mul_of_nonneg_left hv hB
  have hneg_BH_v : -(B * H) ≤ -B * vecL1 v := by
    have h1 : -B * vecL1 v = -(B * vecL1 v) := Int.neg_mul B (vecL1 v)
    omega
  have hmain : ∀ (t : Nat) (ht : t ≤ n),
      InI32Range (prefixDot u v t) ∧
      (prefixDotI32 (fun k => Int32.ofInt (u k)) (fun k => Int32.ofInt (v k)) t ht).toInt =
        prefixDot u v t := by
    intro t ht
    induction t with
    | zero =>
        refine ⟨by unfold InI32Range; simp [prefixDot], ?_⟩
        simp only [prefixDotI32, prefixDot]
        exact int32_ofInt_toInt (by unfold InI32Range; omega)
    | succ t' ih =>
        have hstep := ih (by omega)
        have hpb := prefixDot_bound u v B (t' + 1) hB hu
        have hrange_next : InI32Range (prefixDot u v (t' + 1)) := by
          unfold InI32Range; omega
        refine ⟨hrange_next, ?_⟩
        simp only [prefixDotI32]
        have hu_k : InI32Range (u ⟨t', by omega⟩) := by
          have := hu ⟨t', by omega⟩; unfold InI32Range; omega
        have hv_abs : Int.ofNat (v ⟨t', by omega⟩).natAbs ≤ H :=
          Int.le_trans (abs_le_of_vecL1 v ⟨t', by omega⟩) hv
        have hv_ab := int_abs_bounds (v ⟨t', by omega⟩)
        have hv_k : InI32Range (v ⟨t', by omega⟩) := by
          unfold InI32Range; omega
        have hterm_b := term_abs_mul_bound (v ⟨t', by omega⟩) (u ⟨t', by omega⟩) B hB (hu ⟨t', by omega⟩)
        have hterm_le : B * Int.ofNat (v ⟨t', by omega⟩).natAbs ≤ B * H :=
          Int.mul_le_mul_of_nonneg_left hv_abs hB
        have hterm_ge : -(B * H) ≤ -B * Int.ofNat (v ⟨t', by omega⟩).natAbs := by
          have h1 : -B * Int.ofNat (v ⟨t', by omega⟩).natAbs = -(B * Int.ofNat (v ⟨t', by omega⟩).natAbs) :=
            Int.neg_mul _ _
          omega
        have hmul_range : InI32Range (u ⟨t', by omega⟩ * v ⟨t', by omega⟩) := by
          rw [Int.mul_comm]
          unfold InI32Range; omega
        have hprod_eq : (Int32.ofInt (u ⟨t', by omega⟩) * Int32.ofInt (v ⟨t', by omega⟩)).toInt =
            u ⟨t', by omega⟩ * v ⟨t', by omega⟩ := by
          rw [int32_mul_no_overflow]
          · rw [int32_ofInt_toInt hu_k, int32_ofInt_toInt hv_k]
          · rw [int32_ofInt_toInt hu_k, int32_ofInt_toInt hv_k]; exact hmul_range
        have hsum_eq : prefixDot u v t' + u ⟨t', by omega⟩ * v ⟨t', by omega⟩ =
            prefixDot u v (t' + 1) := (prefixDot_step u v t' (by omega)).symm
        rw [int32_add_no_overflow]
        · rw [hstep.2, hprod_eq, hsum_eq]
        · rw [hstep.2, hprod_eq, hsum_eq]; exact hrange_next
  refine ⟨hmain, ?_⟩
  rw [(hmain n (Nat.le_refl n)).2, prefixDot_full]

/-- Recursive `vecDotI32` overflow-free refinement theorem. -/
theorem vecDotI32_no_overflow_and_eq : ∀ {n : Nat} (u v : Fin n → Int) (B H : Int),
    0 ≤ B → 0 ≤ H → B ≤ 2147483647 → H ≤ 2147483647 → B * H ≤ 2147483647 →
    (∀ k : Fin n, -B ≤ u k ∧ u k ≤ B) → vecL1 v ≤ H →
    InI32Range (vecDot u v) ∧
    (vecDotI32 (fun k => Int32.ofInt (u k)) (fun k => Int32.ofInt (v k))).toInt = vecDot u v
  | 0, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨by unfold InI32Range; simp [vecDot], int32_ofInt_toInt (by unfold InI32Range; omega)⟩
  | _ + 1, u, v, B, H, hB, hH, hB32, hH32, hBH, hu, hv => by
      have htotal_b := holder_linf_l1_bound u v B hB hu
      have hBH_v : B * vecL1 v ≤ B * H := Int.mul_le_mul_of_nonneg_left hv hB
      have hneg_BH_v : -(B * H) ≤ -B * vecL1 v := by
        have h1 : -B * vecL1 v = -(B * vecL1 v) := Int.neg_mul B (vecL1 v)
        omega
      have htot_range : InI32Range (vecDot u v) := by unfold InI32Range; omega
      refine ⟨htot_range, ?_⟩
      simp only [vecDotI32, vecDot]
      have htail_l1 : vecL1 (fun k => v k.succ) ≤ H := by
        simp only [vecL1] at hv
        have h0 : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := Int.natCast_nonneg _
        omega
      have hrec := vecDotI32_no_overflow_and_eq (fun k => u k.succ) (fun k => v k.succ) B H
        hB hH hB32 hH32 hBH (fun k => hu k.succ) htail_l1
      have hu0 : InI32Range (u ⟨0, Nat.zero_lt_succ _⟩) := by
        have := hu ⟨0, Nat.zero_lt_succ _⟩; unfold InI32Range; omega
      have hv0_abs : Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs ≤ H :=
        Int.le_trans (abs_le_of_vecL1 v ⟨0, Nat.zero_lt_succ _⟩) hv
      have hv0_ab := int_abs_bounds (v ⟨0, Nat.zero_lt_succ _⟩)
      have hv0 : InI32Range (v ⟨0, Nat.zero_lt_succ _⟩) := by unfold InI32Range; omega
      have hterm_b := term_abs_mul_bound (v ⟨0, Nat.zero_lt_succ _⟩) (u ⟨0, Nat.zero_lt_succ _⟩) B hB
        (hu ⟨0, Nat.zero_lt_succ _⟩)
      have hterm_le : B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs ≤ B * H :=
        Int.mul_le_mul_of_nonneg_left hv0_abs hB
      have hterm_ge : -(B * H) ≤ -B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := by
        have h1 : -B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs =
            -(B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs) := Int.neg_mul _ _
        omega
      have hmul_range : InI32Range (u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩) := by
        rw [Int.mul_comm]; unfold InI32Range; omega
      have hprod_eq : (Int32.ofInt (u ⟨0, Nat.zero_lt_succ _⟩) * Int32.ofInt (v ⟨0, Nat.zero_lt_succ _⟩)).toInt =
          u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ := by
        rw [int32_mul_no_overflow]
        · rw [int32_ofInt_toInt hu0, int32_ofInt_toInt hv0]
        · rw [int32_ofInt_toInt hu0, int32_ofInt_toInt hv0]; exact hmul_range
      rw [int32_add_no_overflow]
      · rw [hprod_eq, hrec.2]
      · rw [hprod_eq, hrec.2]; exact htot_range

/-- Recursive `vecDotI64` overflow-free refinement theorem. -/
theorem vecDotI64_no_overflow_and_eq : ∀ {n : Nat} (u v : Fin n → Int) (B H : Int),
    0 ≤ B → 0 ≤ H → B ≤ 2147483647 → H ≤ 2147483647 → B * H ≤ 2147483647 →
    (∀ k : Fin n, -B ≤ u k ∧ u k ≤ B) → vecL1 v ≤ H →
    InI64Range (vecDot u v) ∧
    (vecDotI64 (fun k => Int64.ofInt (u k)) (fun k => Int64.ofInt (v k))).toInt = vecDot u v
  | 0, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨by unfold InI64Range; simp [vecDot], int64_ofInt_toInt (by unfold InI64Range; omega)⟩
  | _ + 1, u, v, B, H, hB, hH, hB32, hH32, hBH, hu, hv => by
      have htotal_b := holder_linf_l1_bound u v B hB hu
      have hBH_v : B * vecL1 v ≤ B * H := Int.mul_le_mul_of_nonneg_left hv hB
      have hneg_BH_v : -(B * H) ≤ -B * vecL1 v := by
        have h1 : -B * vecL1 v = -(B * vecL1 v) := Int.neg_mul B (vecL1 v)
        omega
      have htot_range : InI64Range (vecDot u v) := by unfold InI64Range; omega
      refine ⟨htot_range, ?_⟩
      simp only [vecDotI64, vecDot]
      have htail_l1 : vecL1 (fun k => v k.succ) ≤ H := by
        simp only [vecL1] at hv
        have h0 : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := Int.natCast_nonneg _
        omega
      have hrec := vecDotI64_no_overflow_and_eq (fun k => u k.succ) (fun k => v k.succ) B H
        hB hH hB32 hH32 hBH (fun k => hu k.succ) htail_l1
      have hu0 : InI64Range (u ⟨0, Nat.zero_lt_succ _⟩) := by
        have := hu ⟨0, Nat.zero_lt_succ _⟩; unfold InI64Range; omega
      have hv0_abs : Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs ≤ H :=
        Int.le_trans (abs_le_of_vecL1 v ⟨0, Nat.zero_lt_succ _⟩) hv
      have hv0_ab := int_abs_bounds (v ⟨0, Nat.zero_lt_succ _⟩)
      have hv0 : InI64Range (v ⟨0, Nat.zero_lt_succ _⟩) := by unfold InI64Range; omega
      have hterm_b := term_abs_mul_bound (v ⟨0, Nat.zero_lt_succ _⟩) (u ⟨0, Nat.zero_lt_succ _⟩) B hB
        (hu ⟨0, Nat.zero_lt_succ _⟩)
      have hterm_le : B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs ≤ B * H :=
        Int.mul_le_mul_of_nonneg_left hv0_abs hB
      have hterm_ge : -(B * H) ≤ -B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := by
        have h1 : -B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs =
            -(B * Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs) := Int.neg_mul _ _
        omega
      have hmul_range : InI64Range (u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩) := by
        rw [Int.mul_comm]; unfold InI64Range; omega
      have hprod_eq : (Int64.ofInt (u ⟨0, Nat.zero_lt_succ _⟩) * Int64.ofInt (v ⟨0, Nat.zero_lt_succ _⟩)).toInt =
          u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ := by
        rw [int64_mul_no_overflow]
        · rw [int64_ofInt_toInt hu0, int64_ofInt_toInt hv0]
        · rw [int64_ofInt_toInt hu0, int64_ofInt_toInt hv0]; exact hmul_range
      rw [int64_add_no_overflow]
      · rw [hprod_eq, hrec.2]
      · rw [hprod_eq, hrec.2]; exact htot_range

theorem vecSum_bound {n : Nat} (v : Fin n → Int) :
    -vecL1 v ≤ vecSum v ∧ vecSum v ≤ vecL1 v := by
  have h := holder_linf_l1_bound (fun _ : Fin n => (1 : Int)) v 1 (by omega) (fun _ => ⟨by omega, by omega⟩)
  rw [vecDot_const_left] at h
  omega

theorem vecSumI32_no_overflow_and_eq : ∀ {n : Nat} (v : Fin n → Int) (H : Int),
    0 ≤ H → H ≤ 2147483647 → vecL1 v ≤ H →
    InI32Range (vecSum v) ∧ (vecSumI32 (fun k => Int32.ofInt (v k))).toInt = vecSum v
  | 0, _, _, _, _, _ =>
      ⟨by unfold InI32Range; simp [vecSum], int32_ofInt_toInt (by unfold InI32Range; omega)⟩
  | _ + 1, v, H, hH, hH32, hv => by
      have hsb := vecSum_bound v
      have htot : InI32Range (vecSum v) := by unfold InI32Range; omega
      refine ⟨htot, ?_⟩
      simp only [vecSumI32, vecSum]
      have htail_l1 : vecL1 (fun k => v k.succ) ≤ H := by
        simp only [vecL1] at hv
        have h0 : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := Int.natCast_nonneg _
        omega
      have hrec := vecSumI32_no_overflow_and_eq (fun k => v k.succ) H hH hH32 htail_l1
      have hv0_abs : Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs ≤ H :=
        Int.le_trans (abs_le_of_vecL1 v ⟨0, Nat.zero_lt_succ _⟩) hv
      have hv0_ab := int_abs_bounds (v ⟨0, Nat.zero_lt_succ _⟩)
      have hv0 : InI32Range (v ⟨0, Nat.zero_lt_succ _⟩) := by unfold InI32Range; omega
      rw [int32_add_no_overflow]
      · rw [int32_ofInt_toInt hv0, hrec.2]
      · rw [int32_ofInt_toInt hv0, hrec.2]; exact htot

theorem vecSumI64_no_overflow_and_eq : ∀ {n : Nat} (v : Fin n → Int) (H : Int),
    0 ≤ H → H ≤ 2147483647 → vecL1 v ≤ H →
    InI64Range (vecSum v) ∧ (vecSumI64 (fun k => Int64.ofInt (v k))).toInt = vecSum v
  | 0, _, _, _, _, _ =>
      ⟨by unfold InI64Range; simp [vecSum], int64_ofInt_toInt (by unfold InI64Range; omega)⟩
  | _ + 1, v, H, hH, hH32, hv => by
      have hsb := vecSum_bound v
      have htot : InI64Range (vecSum v) := by unfold InI64Range; omega
      refine ⟨htot, ?_⟩
      simp only [vecSumI64, vecSum]
      have htail_l1 : vecL1 (fun k => v k.succ) ≤ H := by
        simp only [vecL1] at hv
        have h0 : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs := Int.natCast_nonneg _
        omega
      have hrec := vecSumI64_no_overflow_and_eq (fun k => v k.succ) H hH hH32 htail_l1
      have hv0_abs : Int.ofNat (v ⟨0, Nat.zero_lt_succ _⟩).natAbs ≤ H :=
        Int.le_trans (abs_le_of_vecL1 v ⟨0, Nat.zero_lt_succ _⟩) hv
      have hv0_ab := int_abs_bounds (v ⟨0, Nat.zero_lt_succ _⟩)
      have hv0 : InI64Range (v ⟨0, Nat.zero_lt_succ _⟩) := by unfold InI64Range; omega
      rw [int64_add_no_overflow]
      · rw [int64_ofInt_toInt hv0, hrec.2]
      · rw [int64_ofInt_toInt hv0, hrec.2]; exact htot

/-- **Exact 4-Way Unrolled `axpy4_i32_row` Micro-Block Overflow Freedom (`aliquot_lwr_v6.rs:279-303`):**
    For any 4 consecutive rows `(a0, a1, a2, a3)` in `[0, 131071]` and any 4 coefficients `(s0, s1, s2, s3)`
    with `|s0| + |s1| + |s2| + |s3| ≤ 548`, the exact `Int32` expression
    `t = s0 * a0 + s1 * a1 + s2 * a2 + s3 * a3` computes the exact mathematical integer sum with
    ZERO overflow (`|t| ≤ 71,826,908 ≪ 2,147,483,647`). -/
theorem axpy4_i32_block_no_overflow
    (a0 a1 a2 a3 s0 s1 s2 s3 : Int)
    (ha0 : 0 ≤ a0 ∧ a0 ≤ 131071) (ha1 : 0 ≤ a1 ∧ a1 ≤ 131071)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 131071) (ha3 : 0 ≤ a3 ∧ a3 ≤ 131071)
    (hs : Int.ofNat s0.natAbs + Int.ofNat s1.natAbs + Int.ofNat s2.natAbs + Int.ofNat s3.natAbs ≤ 548) :
    let t := ((Int32.ofInt s0 * Int32.ofInt a0) + (Int32.ofInt s1 * Int32.ofInt a1)) +
             (Int32.ofInt s2 * Int32.ofInt a2) + (Int32.ofInt s3 * Int32.ofInt a3);
    InI32Range (s0 * a0 + s1 * a1 + s2 * a2 + s3 * a3) ∧
    t.toInt = s0 * a0 + s1 * a1 + s2 * a2 + s3 * a3 := by
  have hb0 := term_abs_mul_bound s0 a0 131071 (by omega) ⟨by omega, ha0.2⟩
  have hb1 := term_abs_mul_bound s1 a1 131071 (by omega) ⟨by omega, ha1.2⟩
  have hb2 := term_abs_mul_bound s2 a2 131071 (by omega) ⟨by omega, ha2.2⟩
  have hb3 := term_abs_mul_bound s3 a3 131071 (by omega) ⟨by omega, ha3.2⟩
  have hab0 := int_abs_bounds s0
  have hab1 := int_abs_bounds s1
  have hab2 := int_abs_bounds s2
  have hab3 := int_abs_bounds s3
  have hp0 : (Int32.ofInt s0 * Int32.ofInt a0).toInt = s0 * a0 := by
    rw [int32_mul_no_overflow] <;>
    · rw [int32_ofInt_toInt (by unfold InI32Range; omega), int32_ofInt_toInt (by unfold InI32Range; omega)]
      try (unfold InI32Range; omega)
  have hp1 : (Int32.ofInt s1 * Int32.ofInt a1).toInt = s1 * a1 := by
    rw [int32_mul_no_overflow] <;>
    · rw [int32_ofInt_toInt (by unfold InI32Range; omega), int32_ofInt_toInt (by unfold InI32Range; omega)]
      try (unfold InI32Range; omega)
  have hp2 : (Int32.ofInt s2 * Int32.ofInt a2).toInt = s2 * a2 := by
    rw [int32_mul_no_overflow] <;>
    · rw [int32_ofInt_toInt (by unfold InI32Range; omega), int32_ofInt_toInt (by unfold InI32Range; omega)]
      try (unfold InI32Range; omega)
  have hp3 : (Int32.ofInt s3 * Int32.ofInt a3).toInt = s3 * a3 := by
    rw [int32_mul_no_overflow] <;>
    · rw [int32_ofInt_toInt (by unfold InI32Range; omega), int32_ofInt_toInt (by unfold InI32Range; omega)]
      try (unfold InI32Range; omega)
  have hsum01 : ((Int32.ofInt s0 * Int32.ofInt a0) + (Int32.ofInt s1 * Int32.ofInt a1)).toInt =
      s0 * a0 + s1 * a1 := by
    rw [int32_add_no_overflow]
    · rw [hp0, hp1]
    · rw [hp0, hp1]; unfold InI32Range; omega
  have hsum012 : (((Int32.ofInt s0 * Int32.ofInt a0) + (Int32.ofInt s1 * Int32.ofInt a1)) +
      (Int32.ofInt s2 * Int32.ofInt a2)).toInt = s0 * a0 + s1 * a1 + s2 * a2 := by
    rw [int32_add_no_overflow]
    · rw [hsum01, hp2]
    · rw [hsum01, hp2]; unfold InI32Range; omega
  refine ⟨by unfold InI32Range; omega, ?_⟩
  rw [int32_add_no_overflow]
  · rw [hsum012, hp3]
  · rw [hsum012, hp3]; unfold InI32Range; omega

/-- Helper: any 4 distinct indices in `Fin n` have sum of absolute values `≤ vecL1 s`. -/
private theorem abs_sum4_le_vecL1 {n : Nat} (s : Fin n → Int)
    (i0 i1 i2 i3 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    Int.ofNat (s i0).natAbs + Int.ofNat (s i1).natAbs +
      Int.ofNat (s i2).natAbs + Int.ofNat (s i3).natAbs ≤ vecL1 s := by
  let mask : Fin n → Bool := fun k =>
    decide (k = i0 ∨ k = i1 ∨ k = i2 ∨ k = i3)
  have hle : ∀ {m : Nat} (v : Fin m → Int) (p : Fin m → Bool),
      vecDot (fun k => if p k then Int.ofNat (v k).natAbs else 0) (fun _ => 1) ≤ vecL1 v := by
    intro m v p
    induction m with
    | zero => simp [vecDot, vecL1]
    | succ m' ih =>
        simp only [vecDot, vecL1, Int.mul_one]
        have htail := ih (fun k => v k.succ) (fun k => p k.succ)
        have h0 : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ m'⟩).natAbs := Int.natCast_nonneg _
        cases p ⟨0, Nat.zero_lt_succ m'⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; omega
        · simp only [↓reduceIte]; omega
  have hsum_eq : ∀ {m : Nat} (f : Fin m → Int) (j0 j1 j2 j3 : Fin m),
      j0 ≠ j1 → j0 ≠ j2 → j0 ≠ j3 → j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
      vecDot (fun k => if decide (k = j0 ∨ k = j1 ∨ k = j2 ∨ k = j3) then f k else 0) (fun _ => 1) =
        f j0 + f j1 + f j2 + f j3 := by
    intro m f j0 j1 j2 j3 d01 d02 d03 d12 d13 d23
    have hsingle : ∀ (x : Fin m),
        vecDot (fun k => if k = x then f k else 0) (fun _ => 1) = f x := by
      intro x
      clear j0 j1 j2 j3 d01 d02 d03 d12 d13 d23
      induction m with
      | zero => exact Fin.elim0 x
      | succ m' ih =>
          cases x using Fin.cases with
          | zero =>
              simp only [vecDot, Int.mul_one]
              have h0eq : (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) = 0 := rfl
              have hz : (fun k : Fin m' => if k.succ = (0 : Fin (m' + 1)) then f k.succ else 0) =
                  fun _ => 0 := by
                funext k; simp [Fin.succ_ne_zero]
              rw [h0eq, hz, vecDot_zero_left, Int.add_zero]
              simp only [↓reduceIte]
          | succ x' =>
              simp only [vecDot]
              have h0ne : (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) ≠ x'.succ := (Fin.succ_ne_zero x').symm
              simp only [h0ne, ↓reduceIte, Int.zero_mul, Int.zero_add]
              have hsub : (fun k : Fin m' => if k.succ = x'.succ then f k.succ else 0) =
                  (fun k : Fin m' => if k = x' then f k.succ else 0) := by
                funext k
                by_cases hkx : k = x'
                · subst hkx; simp
                · have hne : k.succ ≠ x'.succ := fun h => hkx (Fin.succ_inj.mp h)
                  simp [hkx, hne]
              rw [hsub]
              exact ih (fun k => f k.succ) x'
    have hsplit : (fun k : Fin m => if decide (k = j0 ∨ k = j1 ∨ k = j2 ∨ k = j3) then f k else 0) =
        (fun k =>
          ((if k = j0 then f k else 0) + (if k = j1 then f k else 0)) +
          ((if k = j2 then f k else 0) + (if k = j3 then f k else 0))) := by
      funext k
      by_cases c0 : k = j0
      · subst c0; simp [d01, d02, d03]
      · by_cases c1 : k = j1
        · subst c1; simp [c0, d12, d13]
        · by_cases c2 : k = j2
          · subst c2; simp [c0, c1, d23]
          · by_cases c3 : k = j3
            · subst c3; simp [c0, c1, c2]
            · simp [c0, c1, c2, c3]
    rw [hsplit, vecDot_add_left, vecDot_add_left, vecDot_add_left,
        hsingle j0, hsingle j1, hsingle j2, hsingle j3]
    omega
  have h1 := hle s mask
  have h2 := hsum_eq (fun k => Int.ofNat (s k).natAbs) i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
  dsimp only [mask] at h1
  omega

/-- Exact left-folded `prefixSumI32` overflow-free refinement matching Rust's `c_r` / `c_s` loops. -/
theorem prefixSumI32_no_overflow_and_eq {n : Nat} (v : Fin n → Int) (H : Int)
    (hH : 0 ≤ H) (hH32 : H ≤ 2147483647) (hv : vecL1 v ≤ H) :
    (∀ (t : Nat) (ht : t ≤ n),
      InI32Range (prefixSum v t) ∧
      (prefixSumI32 (fun k => Int32.ofInt (v k)) t ht).toInt = prefixSum v t) ∧
    (prefixSumI32 (fun k => Int32.ofInt (v k)) n (Nat.le_refl n)).toInt = vecSum v := by
  have hps_eq : ∀ (t : Nat), prefixSum v t = prefixDot (fun _ => (1 : Int)) v t := by
    intro t
    induction n generalizing t with
    | zero => cases t <;> rfl
    | succ m ih =>
        cases t with
        | zero => rfl
        | succ t' =>
            simp only [prefixSum, prefixDot, Int.one_mul]
            rw [ih (fun k => v k.succ) (by
              simp only [vecL1] at hv
              have : 0 ≤ Int.ofNat (v ⟨0, Nat.zero_lt_succ m⟩).natAbs := Int.natCast_nonneg _
              omega) t']
  have hps_step : ∀ (t : Nat) (ht : t < n), prefixSum v (t + 1) = prefixSum v t + v ⟨t, ht⟩ := by
    intro t ht
    rw [hps_eq (t + 1), hps_eq t, prefixDot_step (fun _ => (1 : Int)) v t ht, Int.one_mul]
  have hps_full : prefixSum v n = vecSum v := by
    rw [hps_eq n, prefixDot_full, vecDot_const_left, Int.one_mul]
  have hmain : ∀ (t : Nat) (ht : t ≤ n),
      InI32Range (prefixSum v t) ∧
      (prefixSumI32 (fun k => Int32.ofInt (v k)) t ht).toInt = prefixSum v t := by
    intro t ht
    induction t with
    | zero =>
        refine ⟨by unfold InI32Range; simp [prefixSum], ?_⟩
        simp only [prefixSumI32, prefixSum]
        exact int32_ofInt_toInt (by unfold InI32Range; omega)
    | succ t' ih =>
        have hprev := ih (by omega)
        have hpb := prefixDot_bound (fun _ => (1 : Int)) v 1 (t' + 1) (by omega) (fun _ => ⟨by omega, by omega⟩)
        rw [← hps_eq] at hpb
        have hrange_next : InI32Range (prefixSum v (t' + 1)) := by unfold InI32Range; omega
        refine ⟨hrange_next, ?_⟩
        simp only [prefixSumI32]
        have hv_abs : Int.ofNat (v ⟨t', by omega⟩).natAbs ≤ H :=
          Int.le_trans (abs_le_of_vecL1 v ⟨t', by omega⟩) hv
        have hv_ab := int_abs_bounds (v ⟨t', by omega⟩)
        have hv_k : InI32Range (v ⟨t', by omega⟩) := by unfold InI32Range; omega
        rw [int32_add_no_overflow]
        · rw [hprev.2, int32_ofInt_toInt hv_k, ← hps_step t' (by omega)]
        · rw [hprev.2, int32_ofInt_toInt hv_k, ← hps_step t' (by omega)]; exact hrange_next
  exact ⟨hmain, by rw [(hmain n (Nat.le_refl n)).2, hps_full]⟩

/-- Exact multi-block 4-way unrolled `axpy4_i32_row` loop (`aliquot_lwr_v6.rs:519-545`). -/
def axpy4ChunkDotI32 {n : Nat} (a s : Fin n → Int32) : (q : Nat) → 4 * q ≤ n → Int32
  | 0, _ => Int32.ofInt 0
  | q + 1, hq =>
      let prev := axpy4ChunkDotI32 a s q (by omega)
      let t :=
        ((s ⟨4 * q, by omega⟩ * a ⟨4 * q, by omega⟩) +
         (s ⟨4 * q + 1, by omega⟩ * a ⟨4 * q + 1, by omega⟩)) +
        (s ⟨4 * q + 2, by omega⟩ * a ⟨4 * q + 2, by omega⟩) +
        (s ⟨4 * q + 3, by omega⟩ * a ⟨4 * q + 3, by omega⟩)
      prev + t

/-- Scalar tail loop following `axpy4_i32_row` (`aliquot_lwr_v6.rs:546-555`). -/
def axpy4TailDotI32 {n : Nat} (a s : Fin n → Int32) (base : Nat) :
    (rem : Nat) → base + rem ≤ n → Int32 → Int32
  | 0, _, acc => acc
  | r + 1, hr, acc =>
      axpy4TailDotI32 a s base r (by omega) acc + s ⟨base + r, by omega⟩ * a ⟨base + r, by omega⟩

/-- Complete `aliquot_lwr_v6.rs:519-555` 4-way unrolled + scalar-tail `R * A` accumulator. -/
def axpy4DotI32 {n : Nat} (a s : Fin n → Int32) : Int32 :=
  axpy4TailDotI32 a s (4 * (n / 4)) (n % 4) (by omega) (axpy4ChunkDotI32 a s (n / 4) (by omega))

/-- **Theorem (Full Multi-Block `axpy4_i32_row` + Tail Loop Zero-Overflow Refinement — `aliquot_lwr_v6.rs:519-555`):**
    For EVERY dimension `n` (including `n = 944`), EVERY `A` column in `[0, 131071]`, and EVERY secret
    row `s` with `‖s‖₁ ≤ 548`, EVERY 4-term micro-sum AND EVERY running accumulator update in
    `axpy4ChunkDotI32` + `axpy4TailDotI32` stays strictly within `[-71,826,908, +71,826,908] ⊂ InI32Range`
    with ZERO overflow, and `axpy4DotI32` matches BOTH exact `vecDot` AND left-folded `prefixDotI32` bit-for-bit! -/
theorem axpy4_i32_loop_no_overflow_and_eq {n : Nat} (a s : Fin n → Int)
    (ha : ∀ k : Fin n, 0 ≤ a k ∧ a k ≤ 131071)
    (hs : vecL1 s ≤ 548) :
    let a32 := fun k => Int32.ofInt (a k)
    let s32 := fun k => Int32.ofInt (s k);
    (∀ (q : Nat) (hq : 4 * q ≤ n),
      InI32Range (prefixDot a s (4 * q)) ∧
      (axpy4ChunkDotI32 a32 s32 q hq).toInt = prefixDot a s (4 * q)) ∧
    (axpy4DotI32 a32 s32).toInt = vecDot a s ∧
    axpy4DotI32 a32 s32 = prefixDotI32 a32 s32 n (Nat.le_refl n) := by
  let a32 := fun k => Int32.ofInt (a k)
  let s32 := fun k => Int32.ofInt (s k)
  have ha_sym : ∀ k : Fin n, -131071 ≤ a k ∧ a k ≤ 131071 := fun k => ⟨by have := (ha k).1; omega, (ha k).2⟩
  have hchunk : ∀ (q : Nat) (hq : 4 * q ≤ n),
      InI32Range (prefixDot a s (4 * q)) ∧
      (axpy4ChunkDotI32 a32 s32 q hq).toInt = prefixDot a s (4 * q) := by
    intro q hq
    induction q with
    | zero =>
        refine ⟨by unfold InI32Range; simp [Nat.mul_zero, prefixDot], ?_⟩
        simp only [Nat.mul_zero, axpy4ChunkDotI32, prefixDot]
        exact int32_ofInt_toInt (by unfold InI32Range; omega)
    | succ q' ih =>
        have hprev := ih (by omega)
        have hpb := prefixDot_bound a s 131071 (4 * (q' + 1)) (by omega) ha_sym
        have hrange_next : InI32Range (prefixDot a s (4 * (q' + 1))) := by unfold InI32Range; omega
        refine ⟨hrange_next, ?_⟩
        simp only [axpy4ChunkDotI32]
        let i0 : Fin n := ⟨4 * q', by omega⟩
        let i1 : Fin n := ⟨4 * q' + 1, by omega⟩
        let i2 : Fin n := ⟨4 * q' + 2, by omega⟩
        let i3 : Fin n := ⟨4 * q' + 3, by omega⟩
        have hs4 : Int.ofNat (s i0).natAbs + Int.ofNat (s i1).natAbs +
            Int.ofNat (s i2).natAbs + Int.ofNat (s i3).natAbs ≤ 548 :=
          Int.le_trans (abs_sum4_le_vecL1 s i0 i1 i2 i3
            (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)
            (by intro h; have := congrArg Fin.val h; simp [i0, i2] at this)
            (by intro h; have := congrArg Fin.val h; simp [i0, i3] at this)
            (by intro h; have := congrArg Fin.val h; simp [i1, i2] at this)
            (by intro h; have := congrArg Fin.val h; simp [i1, i3] at this)
            (by intro h; have := congrArg Fin.val h; simp [i2, i3] at this)) hs
        have hblk := axpy4_i32_block_no_overflow (a i0) (a i1) (a i2) (a i3) (s i0) (s i1) (s i2) (s i3)
          (ha i0) (ha i1) (ha i2) (ha i3) hs4
        have hstep4 : prefixDot a s (4 * q') + (s i0 * a i0 + s i1 * a i1 + s i2 * a i2 + s i3 * a i3) =
            prefixDot a s (4 * (q' + 1)) := by
          have h1 := prefixDot_step a s (4 * q') (by omega)
          have h2 := prefixDot_step a s (4 * q' + 1) (by omega)
          have h3 := prefixDot_step a s (4 * q' + 2) (by omega)
          have h4 := prefixDot_step a s (4 * q' + 3) (by omega)
          have heq : 4 * (q' + 1) = 4 * q' + 3 + 1 := by omega
          rw [heq, h4, h3, h2, h1]
          have c0 : a i0 * s i0 = s i0 * a i0 := Int.mul_comm _ _
          have c1 : a i1 * s i1 = s i1 * a i1 := Int.mul_comm _ _
          have c2 : a i2 * s i2 = s i2 * a i2 := Int.mul_comm _ _
          have c3 : a i3 * s i3 = s i3 * a i3 := Int.mul_comm _ _
          change _ = (((prefixDot a s (4 * q') + a i0 * s i0) + a i1 * s i1) + a i2 * s i2) + a i3 * s i3
          rw [c0, c1, c2, c3]
          omega
        rw [int32_add_no_overflow]
        · rw [hprev.2, hblk.2, hstep4]
        · rw [hprev.2, hblk.2, hstep4]; exact hrange_next
  have htail : ∀ (base rem : Nat) (hbr : base + rem ≤ n) (acc : Int32),
      acc.toInt = prefixDot a s base →
      (axpy4TailDotI32 a32 s32 base rem hbr acc).toInt = prefixDot a s (base + rem) := by
    intro base rem hbr acc hacc
    induction rem with
    | zero => simpa [axpy4TailDotI32] using hacc
    | succ r' ih =>
        have hprev := ih (by omega)
        simp only [axpy4TailDotI32]
        let idx : Fin n := ⟨base + r', by omega⟩
        have hpb := prefixDot_bound a s 131071 (base + r' + 1) (by omega) ha_sym
        have hrange_next : InI32Range (prefixDot a s (base + (r' + 1))) := by
          have heq : base + (r' + 1) = base + r' + 1 := by omega
          rw [heq]; unfold InI32Range; omega
        have ha_i : InI32Range (a idx) := by have := ha idx; unfold InI32Range; omega
        have hs_abs : Int.ofNat (s idx).natAbs ≤ 548 := Int.le_trans (abs_le_of_vecL1 s idx) hs
        have hs_ab := int_abs_bounds (s idx)
        have hs_i : InI32Range (s idx) := by unfold InI32Range; omega
        have htb := term_abs_mul_bound (s idx) (a idx) 131071 (by omega) (ha_sym idx)
        have hmul_rng : InI32Range (s idx * a idx) := by unfold InI32Range; omega
        have hprod : (s32 idx * a32 idx).toInt = s idx * a idx := by
          rw [int32_mul_no_overflow]
          · rw [int32_ofInt_toInt hs_i, int32_ofInt_toInt ha_i]
          · rw [int32_ofInt_toInt hs_i, int32_ofInt_toInt ha_i]; exact hmul_rng
        have hstep : prefixDot a s (base + r') + s idx * a idx = prefixDot a s (base + (r' + 1)) := by
          have heq : base + (r' + 1) = base + r' + 1 := by omega
          rw [heq, prefixDot_step a s (base + r') (by omega), Int.mul_comm]
        rw [int32_add_no_overflow]
        · rw [hprev, hprod, hstep]
        · rw [hprev, hprod, hstep]; exact hrange_next
  have htot : (axpy4DotI32 a32 s32).toInt = vecDot a s := by
    unfold axpy4DotI32
    rw [htail (4 * (n / 4)) (n % 4) (by omega) _ (hchunk (n / 4) (by omega)).2]
    have hdm : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    rw [hdm, prefixDot_full]
  have hpref_eq := (prefixDotI32_no_overflow_and_eq a s 131071 548
    (by omega) (by omega) (by omega) (by omega) (by omega) ha_sym hs).2
  have heq_i32 : axpy4DotI32 a32 s32 = prefixDotI32 a32 s32 n (Nat.le_refl n) := by
    apply Int32.toInt_inj.mp
    rw [htot, hpref_eq]
  exact ⟨hchunk, htot, heq_i32⟩

/-! ### 3. Exact Production-Profile Machine-Range Numeric Certificate -/

/-- **Kernel-Verified Machine Arithmetic Headroom & `DFR = 0` Margin Certificate (`Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1`):**
    Certifies the exact 3-tier `ℓ₁`-shell norm (`h1 = 299, h2 = 87, h3 = 25 ⟹ ‖s‖₁ = 548`, support `411 ≤ 944`),
    every worst-case intermediate operand bound inside signed `i32` (`2,147,483,647`) and `u32`,
    and the `DFR = 0` noise margin `16,367 < 16,384` (`margin = 17 > 0`):
    - `A·S` and `R·A`: `131,071 × 548 = 71,826,908` (`> 29.8×` `i32` headroom)
    - `R·B` and `U·S`: `16,383 × 548 = 8,977,884` (`> 239×` `i32` headroom)
    - Midpoint `16·(R·B) + 7·c_r` and `16·(U·S) + 7·c_s`: `143,649,980` (`> 14.9×` `i32` headroom)
    - Ciphertext encode `w_2q + 16384·m`: `≤ 507,903`
    - Decryption `2048·V + 1023 ≤ 523,263`, `2·u_2q ≤ 524,286`, `d_4q + 16384 ≤ 540,671`
    - Worst-case lifted error `16,367 < 16,384 = 2q/16`. -/
theorem aliquot_lwr_production_i32_i64_bounds_numeric :
    (1 * 299 + 2 * 87 + 3 * 25 = 548) ∧
    (299 + 87 + 25 = 411) ∧ (411 ≤ 944) ∧
    (131071 * 548 = 71826908) ∧ (71826908 < 2147483647) ∧
    (16383 * 548 = 8977884) ∧ (8977884 < 2147483647) ∧
    (7 * 548 = 3836) ∧
    (16 * 8977884 + 3836 = 143649980) ∧ (143649980 < 2147483647) ∧
    (262143 + 16384 * 15 = 507903) ∧ (507903 < 2147483647) ∧
    (2048 * 255 + 1023 = 523263) ∧ (2 * 262143 = 524286) ∧
    (524287 + 16384 = 540671) ∧ (540671 < 2147483647) ∧
    (lwrWorstCaseBound sLWR qLWR pvLWR hMaxLWR hMaxLWR = 16367) ∧ (16367 < 16384) := by
  decide

/-! ### 4. Concrete Rust `i32`/`u32` Operations & End-to-End Refinement to `DFR = 0` -/

/-- Concrete Rust `pke_keygen_ct` entry (`aliquot_lwr_v5.rs:435-493` [`436-446` for `nbar_a == 8`],
    `aliquot_lwr_v6.rs:436-489` [`437-446` for `nbar_a == 4`, `447-458` for `nbar_a == 6`]):
    left-folded `Int32` accumulation followed by `((acc as u32) & 0x1FFFF) >> 3`. -/
def lwrKeyGenB_rust {n nA : Nat} (A : Fin n → Fin n → Int32) (S : Fin n → Fin nA → Int32)
    (k : Fin n) (j : Fin nA) : UInt32 :=
  let acc : Int32 := prefixDotI32 (A k) (fun t => S t j) n (Nat.le_refl n)
  (acc.toUInt32 &&& (131071 : UInt32)) >>> (3 : UInt32)

/-- Concrete Rust `pke_encrypt_ct` `U` entry (`aliquot_lwr_v5.rs:521-555` [conversion `555`],
    `aliquot_lwr_v6.rs:519-557` [conversion `557`]):
    left-folded `Int32` accumulation followed by `((ra_acc as u32) & 0x1FFFF) >> 3`. -/
def lwrEncapsU_rust {n nB : Nat} (A : Fin n → Fin n → Int32) (R : Fin nB → Fin n → Int32)
    (i : Fin nB) (k : Fin n) : UInt32 :=
  let acc : Int32 := prefixDotI32 (fun t => A t k) (R i) n (Nat.le_refl n)
  (acc.toUInt32 &&& (131071 : UInt32)) >>> (3 : UInt32)

/-- Concrete Rust `aliquot_lwr_v6.rs:519-557` 4-way unrolled `axpy4_i32_row` `U` entry. -/
def lwrEncapsU_v6_axpy4_rust {n nB : Nat} (A : Fin n → Fin n → Int32) (R : Fin nB → Fin n → Int32)
    (i : Fin nB) (k : Fin n) : UInt32 :=
  let acc : Int32 := axpy4DotI32 (fun t => A t k) (R i)
  (acc.toUInt32 &&& (131071 : UInt32)) >>> (3 : UInt32)

/-- Concrete Rust `pke_encrypt_ct` `w_2q` entry (`aliquot_lwr_v5.rs:567-586`, `aliquot_lwr_v6.rs:568-591`):
    left-folded `rb_acc` + `c_r` using exact `b_row[j] as i32` (`UInt32.toInt32`),
    followed by `((16 * rb_acc + 7 * c_r) as u32) & 0x3FFFF`. -/
def lwrEncapsW2q_rust {n nA nB : Nat} (B : Fin n → Fin nA → UInt32) (R : Fin nB → Fin n → Int32)
    (i : Fin nB) (j : Fin nA) : UInt32 :=
  let rb : Int32 := prefixDotI32 (fun k => (B k j).toInt32) (R i) n (Nat.le_refl n)
  let cr : Int32 := prefixSumI32 (R i) n (Nat.le_refl n)
  let raw : Int32 := (Int32.ofInt 16) * rb + (Int32.ofInt 7) * cr
  raw.toUInt32 &&& (262143 : UInt32)

/-- Concrete Rust `pke_encrypt_ct` `V` entry (`aliquot_lwr_v5.rs:587-588`, `aliquot_lwr_v6.rs:592-593`):
    `((w_2q + m_sym * 16384) & 0x3FFFF) >> 10`. -/
def lwrEncapsV_rust {nA nB : Nat} (W2q M : Fin nB → Fin nA → UInt32)
    (i : Fin nB) (j : Fin nA) : UInt32 :=
  let wEnc : UInt32 := (W2q i j + M i j * (16384 : UInt32)) &&& (262143 : UInt32)
  wEnc >>> (10 : UInt32)

/-- Concrete Rust `pke_decrypt_ct` `u_2q` entry (`aliquot_lwr_v5.rs:604-610,623-635`, `aliquot_lwr_v6.rs:611-617,631-644`):
    left-folded `us_acc` + `c_s` using exact `u_row[k] as i32` (`UInt32.toInt32`),
    followed by `((16 * us_acc + 7 * c_s) as u32) & 0x3FFFF`. -/
def lwrDecapsU2q_rust {n nA nB : Nat} (U : Fin nB → Fin n → UInt32) (S : Fin n → Fin nA → Int32)
    (i : Fin nB) (j : Fin nA) : UInt32 :=
  let us : Int32 := prefixDotI32 (fun k => (U i k).toInt32) (fun k => S k j) n (Nat.le_refl n)
  let cs : Int32 := prefixSumI32 (fun k => S k j) n (Nat.le_refl n)
  let raw : Int32 := (Int32.ofInt 16) * us + (Int32.ofInt 7) * cs
  raw.toUInt32 &&& (262143 : UInt32)

/-- Concrete Rust `pke_decrypt_ct` lifted difference & 4-bit nibble decoder
    (`aliquot_lwr_v5.rs:636-640`, `aliquot_lwr_v6.rs:645-649`):
    `d_4q = ((2048 * V + 1023).wrapping_sub(2 * u_2q)) & 0x7FFFF; nib = ((d_4q + 16384) & 0x7FFFF) >> 15`. -/
def lwrDecapsEntry_rust {n nA nB : Nat}
    (U : Fin nB → Fin n → UInt32) (V : Fin nB → Fin nA → UInt32) (S : Fin n → Fin nA → Int32)
    (i : Fin nB) (j : Fin nA) : UInt32 :=
  let u2q : UInt32 := lwrDecapsU2q_rust U S i j
  let lhs : UInt32 := (2048 : UInt32) * V i j + (1023 : UInt32)
  let d4q : UInt32 := (lhs - (2 : UInt32) * u2q) &&& (524287 : UInt32)
  ((d4q + (16384 : UInt32)) &&& (524287 : UInt32)) >>> (15 : UInt32)

private theorem uint32_shiftRight_eq_div (x : UInt32) (s : Nat) (hs : s < 32) :
    (x >>> UInt32.ofNat s).toNat = x.toNat / 2 ^ s := by
  rw [UInt32.toNat_shiftRight]
  have hof : (UInt32.ofNat s).toNat % 32 = s := by
    change s % 2 ^ 32 % 32 = s
    have h1 : s % 2 ^ 32 = s := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt hs
  rw [hof, Nat.shiftRight_eq_div_pow]

private theorem uint32_shr3 (x : UInt32) : (x >>> (3 : UInt32)).toNat = x.toNat / 8 :=
  uint32_shiftRight_eq_div x 3 (by decide)

private theorem uint32_shr10 (x : UInt32) : (x >>> (10 : UInt32)).toNat = x.toNat / 1024 :=
  uint32_shiftRight_eq_div x 10 (by decide)

private theorem uint32_shr15 (x : UInt32) : (x >>> (15 : UInt32)).toNat = x.toNat / 32768 :=
  uint32_shiftRight_eq_div x 15 (by decide)

private theorem int32_mask17 (x : Int32) :
    ((x.toUInt32 &&& (131071 : UInt32)).toNat : Int) = x.toInt % 131072 :=
  int32_toUInt32_and_mask_eq_emod x 17 (by decide)

private theorem int32_mask18 (x : Int32) :
    ((x.toUInt32 &&& (262143 : UInt32)).toNat : Int) = x.toInt % 262144 :=
  int32_toUInt32_and_mask_eq_emod x 18 (by decide)

private theorem uint32_sub_mask19 (a b : UInt32) :
    (((a - b) &&& (524287 : UInt32)).toNat : Int) = ((a.toNat : Int) - (b.toNat : Int)) % 524288 :=
  uint32_sub_and_mask_eq_emod a b 19 (by decide)

/-- **Master Bridge 3A Theorem (Exact Rust `i32`/`u32` Overflow-Free Refinement & End-to-End `DFR = 0`):**
    For EVERY dimension `n` (including `n = 944`), EVERY batch geometry `(nA, nB)`
    (Phase 5 `(8,8), (6,11), (4,16)` and Phase 6 `H2.4` `(4,8), (6,6)`), EVERY matrix `A`
    with `0 ≤ A_{k,t} ≤ 131,071`, EVERY secrets `S, R` with `‖S_j‖₁, ‖R_i‖₁ ≤ 548`, and EVERY
    nibble `M_{i,j} ∈ {0, ..., 15}`:
    1. Every intermediate signed `i32` prefix accumulation (`A·S`, `R·A`), bias, and midpoint scaling
       (`16·(R·B)+7·c_r`, `16·(U·S)+7·c_s`) lies strictly in `InI32Range` (`[-143,649,980, +143,649,980] ⊂ [-2^31, 2^31 - 1]`)
       with **ZERO overflow**;
    2. Both left-folded `aliquot_lwr_v5.rs` (`lwrEncapsU_rust`) and 4-way unrolled `aliquot_lwr_v6.rs`
       (`lwrEncapsU_v6_axpy4_rust`) produce bit-for-bit identical `U`, and every concrete Rust `i32`/`u32`
       stage (`B`, `U`, `W2q`, `V`, `U2q`, `DecapsEntry`) refines `AliquotZeroDFR`'s mathematical
       `ℤ` / `ℤ_{4q}` definitions **bit-for-bit**;
    3. Concrete Rust fixed-width decryption recovers `M_{i,j}` with **exact deterministic `DFR = 0`**! -/
theorem aliquot_lwr_rust_i32_u32_refines_zero_dfr {n nA nB : Nat}
    (A : Fin n → Fin n → Int)
    (S : Fin n → Fin nA → Int)
    (R : Fin nB → Fin n → Int)
    (M : Fin nB → Fin nA → Int)
    (hA : ∀ k t, 0 ≤ A k t ∧ A k t ≤ 131071)
    (hS : ∀ j : Fin nA, vecL1 (fun k => S k j) ≤ 548)
    (hR : ∀ i : Fin nB, vecL1 (R i) ≤ 548)
    (hM : ∀ (i : Fin nB) (j : Fin nA), 0 ≤ M i j ∧ M i j ≤ 15)
    (i : Fin nB) (j : Fin nA) :
    let A32 := fun k t => Int32.ofInt (A k t)
    let S32 := fun k c => Int32.ofInt (S k c)
    let R32 := fun r k => Int32.ofInt (R r k)
    let M32 := fun r c => UInt32.ofNat (M r c).toNat
    let B_rs := lwrKeyGenB_rust A32 S32
    let U_rs := lwrEncapsU_rust A32 R32
    let U_v6 := lwrEncapsU_v6_axpy4_rust A32 R32
    let W2q_rs := lwrEncapsW2q_rust B_rs R32
    let V_rs := lwrEncapsV_rust W2q_rs M32;
    -- (1) Explicit `InI32Range` overflow-freedom invariants across all stages:
    ((∀ k t, t ≤ n → InI32Range (prefixDot (A k) (fun idx => S idx j) t)) ∧
     (∀ k t, t ≤ n → InI32Range (prefixDot (fun idx => A idx k) (R i) t)) ∧
     InI32Range (16 * vecDot (R i) (fun k => lwrKeyGenB A S k j) + 7 * vecSum (R i)) ∧
     InI32Range (16 * vecDot (fun k => lwrEncapsU A R i k) (fun k => S k j) + 7 * vecSum (fun k => S k j))) ∧
    -- (2) Stage-by-stage exact refinement to `AliquotZeroDFR` (including v6 `axpy4_i32_row` parity):
    (∀ k, ((B_rs k j).toNat : Int) = lwrKeyGenB A S k j) ∧
    (∀ k, U_v6 i k = U_rs i k ∧ ((U_rs i k).toNat : Int) = lwrEncapsU A R i k) ∧
    (((W2q_rs i j).toNat : Int) = lwrEncapsW2q (lwrKeyGenB A S) R i j) ∧
    (((V_rs i j).toNat : Int) = lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j) ∧
    -- (3) Concrete Rust `i32`/`u32` end-to-end exact `DFR = 0`:
    (((lwrDecapsEntry_rust U_rs V_rs S32 i j).toNat : Int) = M i j) := by
  let A32 := fun k t => Int32.ofInt (A k t)
  let S32 := fun k c => Int32.ofInt (S k c)
  let R32 := fun r k => Int32.ofInt (R r k)
  let M32 := fun r c => UInt32.ofNat (M r c).toNat
  let B_rs := lwrKeyGenB_rust A32 S32
  let U_rs := lwrEncapsU_rust A32 R32
  let U_v6 := lwrEncapsU_v6_axpy4_rust A32 R32
  let W2q_rs := lwrEncapsW2q_rust B_rs R32
  let V_rs := lwrEncapsV_rust W2q_rs M32
  -- Overflow-freedom of every prefix of `A·S` and `R·A`:
  have hAS_ovf : ∀ k t, t ≤ n → InI32Range (prefixDot (A k) (fun idx => S idx j) t) := by
    intro k t ht
    exact ((prefixDotI32_no_overflow_and_eq (A k) (fun idx => S idx j) 131071 548
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun idx => ⟨by have := (hA k idx).1; omega, (hA k idx).2⟩) (hS j)).1 t ht).1
  have hRA_ovf : ∀ k t, t ≤ n → InI32Range (prefixDot (fun idx => A idx k) (R i) t) := by
    intro k t ht
    exact ((prefixDotI32_no_overflow_and_eq (fun idx => A idx k) (R i) 131071 548
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun idx => ⟨by have := (hA idx k).1; omega, (hA idx k).2⟩) (hR i)).1 t ht).1
  -- Stage 1: `B_rs k j = lwrKeyGenB A S k j` (left-folded `prefixDotI32`)
  have hB : ∀ k, ((B_rs k j).toNat : Int) = lwrKeyGenB A S k j := by
    intro k
    dsimp only [B_rs, lwrKeyGenB_rust, lwrKeyGenB, A32, S32]
    have hdot := prefixDotI32_no_overflow_and_eq (A k) (fun t => S t j) 131071 548
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t => ⟨by have := (hA k t).1; omega, (hA k t).2⟩) (hS j)
    rw [uint32_shr3, Int.natCast_ediv, int32_mask17, hdot.2]
    rfl
  -- Stage 2: `U_v6 i k = U_rs i k` and `U_rs i k = lwrEncapsU A R i k`
  have hU_full : ∀ k, U_v6 i k = U_rs i k ∧ ((U_rs i k).toNat : Int) = lwrEncapsU A R i k := by
    intro k
    have hdot := prefixDotI32_no_overflow_and_eq (fun t => A t k) (R i) 131071 548
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t => ⟨by have := (hA t k).1; omega, (hA t k).2⟩) (hR i)
    have hax := axpy4_i32_loop_no_overflow_and_eq (fun t => A t k) (R i) (fun t => hA t k) (hR i)
    refine ⟨?_, ?_⟩
    · dsimp only [U_v6, U_rs, lwrEncapsU_v6_axpy4_rust, lwrEncapsU_rust, A32, R32]
      rw [hax.2.2]
    · dsimp only [U_rs, lwrEncapsU_rust, lwrEncapsU, A32, R32]
      rw [uint32_shr3, Int.natCast_ediv, int32_mask17, hdot.2, vecDot_comm]
      rfl
  have hU : ∀ k, ((U_rs i k).toNat : Int) = lwrEncapsU A R i k := fun k => (hU_full k).2
  -- Bounds on `B` and `U` entries (`0 ≤ B_kj, U_ik ≤ 16383`):
  have hB_rng : ∀ k, -16383 ≤ ((B_rs k j).toNat : Int) ∧ ((B_rs k j).toNat : Int) ≤ 16383 := by
    intro k; rw [hB k]; unfold lwrKeyGenB; omega
  have hU_rng : ∀ k, -16383 ≤ ((U_rs i k).toNat : Int) ∧ ((U_rs i k).toNat : Int) ≤ 16383 := by
    intro k; rw [hU k]; unfold lwrEncapsU; omega
  -- Exact `(B_rs k j).toInt32 = Int32.ofInt (B_rs k j).toNat` (Rust `b_row[j] as i32`):
  have hB_toInt32 : (fun k => (B_rs k j).toInt32) = (fun k => Int32.ofInt ((B_rs k j).toNat : Int)) := by
    funext k
    apply Int32.toInt_inj.mp
    have hk := hB_rng k
    rw [uint32_toInt32_toInt_of_le (B_rs k j) (by omega), int32_ofInt_toInt (by unfold InI32Range; omega)]
  have hU_toInt32 : (fun k => (U_rs i k).toInt32) = (fun k => Int32.ofInt ((U_rs i k).toNat : Int)) := by
    funext k
    apply Int32.toInt_inj.mp
    have hk := hU_rng k
    rw [uint32_toInt32_toInt_of_le (U_rs i k) (by omega), int32_ofInt_toInt (by unfold InI32Range; omega)]
  -- Overflow-freedom of midpoint expressions `16*(R·B) + 7*c_r` and `16*(U·S) + 7*c_s`:
  have hW_mid_ovf : InI32Range (16 * vecDot (R i) (fun k => lwrKeyGenB A S k j) + 7 * vecSum (R i)) := by
    have h1 := holder_linf_l1_bound (fun k => lwrKeyGenB A S k j) (R i) 16383 (by omega)
      (fun k => by unfold lwrKeyGenB; omega)
    have h2 := vecSum_bound (R i)
    have hR_le := hR i
    rw [vecDot_comm]
    unfold InI32Range; omega
  have hU_mid_ovf : InI32Range (16 * vecDot (fun k => lwrEncapsU A R i k) (fun k => S k j) + 7 * vecSum (fun k => S k j)) := by
    have h1 := holder_linf_l1_bound (fun k => lwrEncapsU A R i k) (fun k => S k j) 16383 (by omega)
      (fun k => by unfold lwrEncapsU; omega)
    have h2 := vecSum_bound (fun k => S k j)
    have hS_le := hS j
    unfold InI32Range; omega
  -- Stage 3: `W2q_rs i j = lwrEncapsW2q B R i j`
  have hW2q : ((W2q_rs i j).toNat : Int) = lwrEncapsW2q (lwrKeyGenB A S) R i j := by
    dsimp only [W2q_rs, lwrEncapsW2q_rust, lwrEncapsW2q, R32]
    rw [hB_toInt32]
    have hrb := prefixDotI32_no_overflow_and_eq (fun k => ((B_rs k j).toNat : Int)) (R i) 16383 548
      (by omega) (by omega) (by omega) (by omega) (by omega) hB_rng (hR i)
    have hcr := prefixSumI32_no_overflow_and_eq (R i) 548 (by omega) (by omega) (hR i)
    have hrb_b := holder_linf_l1_bound (fun k => ((B_rs k j).toNat : Int)) (R i) 16383 (by omega) hB_rng
    have hcr_b := vecSum_bound (R i)
    have h16_toInt : (Int32.ofInt 16).toInt = 16 := int32_ofInt_toInt (by unfold InI32Range; omega)
    have h7_toInt : (Int32.ofInt 7).toInt = 7 := int32_ofInt_toInt (by unfold InI32Range; omega)
    have hR_le := hR i
    have hraw_eq :
        ((Int32.ofInt 16) * prefixDotI32 (fun k => Int32.ofInt ((B_rs k j).toNat : Int))
            (fun k => Int32.ofInt (R i k)) n (Nat.le_refl n) +
         (Int32.ofInt 7) * prefixSumI32 (fun k => Int32.ofInt (R i k)) n (Nat.le_refl n)).toInt =
        16 * vecDot (fun k => ((B_rs k j).toNat : Int)) (R i) + 7 * vecSum (R i) := by
      have hm1 : ((Int32.ofInt 16) * prefixDotI32 (fun k => Int32.ofInt ((B_rs k j).toNat : Int))
          (fun k => Int32.ofInt (R i k)) n (Nat.le_refl n)).toInt =
          16 * vecDot (fun k => ((B_rs k j).toNat : Int)) (R i) := by
        rw [int32_mul_no_overflow]
        · rw [h16_toInt, hrb.2]
        · rw [h16_toInt, hrb.2]; unfold InI32Range; omega
      have hm2 : ((Int32.ofInt 7) * prefixSumI32 (fun k => Int32.ofInt (R i k)) n (Nat.le_refl n)).toInt =
          7 * vecSum (R i) := by
        rw [int32_mul_no_overflow]
        · rw [h7_toInt, hcr.2]
        · rw [h7_toInt, hcr.2]; unfold InI32Range; omega
      rw [int32_add_no_overflow]
      · rw [hm1, hm2]
      · rw [hm1, hm2]; unfold InI32Range; omega
    rw [int32_mask18, hraw_eq, vecDot_comm]
    have hBf : (fun k => ((B_rs k j).toNat : Int)) = (fun k => lwrKeyGenB A S k j) := funext hB
    rw [hBf]
  -- Stage 4: `V_rs i j = lwrEncapsV W2q M i j`
  have hV : ((V_rs i j).toNat : Int) = lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j := by
    dsimp only [V_rs, lwrEncapsV_rust, lwrEncapsV, M32]
    have hM_ij := hM i j
    have hW_b : 0 ≤ (W2q_rs i j).toNat ∧ (W2q_rs i j).toNat ≤ 262143 := by
      have : ((W2q_rs i j).toNat : Int) = lwrEncapsW2q (lwrKeyGenB A S) R i j := hW2q
      unfold lwrEncapsW2q at this
      omega
    rw [uint32_shr10, Int.natCast_ediv]
    have hM_nat : (UInt32.ofNat (M i j).toNat).toNat = (M i j).toNat := by
      change (M i j).toNat % 2 ^ 32 = (M i j).toNat
      exact Nat.mod_eq_of_lt (by omega)
    have h16384_nat : (16384 : UInt32).toNat = 16384 := rfl
    have hmul_nat : (UInt32.ofNat (M i j).toNat * (16384 : UInt32)).toNat = (M i j).toNat * 16384 := by
      rw [UInt32.toNat_mul, hM_nat, h16384_nat]
      exact Nat.mod_eq_of_lt (by omega)
    have hadd_nat : (W2q_rs i j + UInt32.ofNat (M i j).toNat * (16384 : UInt32)).toNat =
        (W2q_rs i j).toNat + (M i j).toNat * 16384 := by
      rw [UInt32.toNat_add, hmul_nat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_and, hadd_nat]
    have h262 : (262143 : UInt32).toNat = 2 ^ 18 - 1 := rfl
    rw [h262, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod]
    have hM_cast : ((M i j).toNat : Int) = M i j := Int.toNat_of_nonneg hM_ij.1
    have hnum : (((W2q_rs i j).toNat + (M i j).toNat * 16384 : Nat) : Int) =
        lwrEncapsW2q (lwrKeyGenB A S) R i j + 16384 * M i j := by
      rw [Int.natCast_add, Int.natCast_mul, hW2q, hM_cast, Int.mul_comm]; rfl
    rw [hnum]
    rfl
  -- Stage 5: `lwrDecapsU2q_rust` and `lwrDecapsEntry_rust` refine `AliquotZeroDFR`
  have hU2q : ((lwrDecapsU2q_rust U_rs S32 i j).toNat : Int) =
      lwrDecapsU2q (lwrEncapsU A R) S i j := by
    dsimp only [lwrDecapsU2q_rust, lwrDecapsU2q, S32]
    rw [hU_toInt32]
    have hus := prefixDotI32_no_overflow_and_eq (fun k => ((U_rs i k).toNat : Int)) (fun k => S k j) 16383 548
      (by omega) (by omega) (by omega) (by omega) (by omega) hU_rng (hS j)
    have hcs := prefixSumI32_no_overflow_and_eq (fun k => S k j) 548 (by omega) (by omega) (hS j)
    have hus_b := holder_linf_l1_bound (fun k => ((U_rs i k).toNat : Int)) (fun k => S k j) 16383 (by omega) hU_rng
    have hcs_b := vecSum_bound (fun k => S k j)
    have h16_toInt : (Int32.ofInt 16).toInt = 16 := int32_ofInt_toInt (by unfold InI32Range; omega)
    have h7_toInt : (Int32.ofInt 7).toInt = 7 := int32_ofInt_toInt (by unfold InI32Range; omega)
    have hS_le := hS j
    have hraw_eq :
        ((Int32.ofInt 16) * prefixDotI32 (fun k => Int32.ofInt ((U_rs i k).toNat : Int))
            (fun k => Int32.ofInt (S k j)) n (Nat.le_refl n) +
         (Int32.ofInt 7) * prefixSumI32 (fun k => Int32.ofInt (S k j)) n (Nat.le_refl n)).toInt =
        16 * vecDot (fun k => ((U_rs i k).toNat : Int)) (fun k => S k j) + 7 * vecSum (fun k => S k j) := by
      have hm1 : ((Int32.ofInt 16) * prefixDotI32 (fun k => Int32.ofInt ((U_rs i k).toNat : Int))
          (fun k => Int32.ofInt (S k j)) n (Nat.le_refl n)).toInt =
          16 * vecDot (fun k => ((U_rs i k).toNat : Int)) (fun k => S k j) := by
        rw [int32_mul_no_overflow]
        · rw [h16_toInt, hus.2]
        · rw [h16_toInt, hus.2]; unfold InI32Range; omega
      have hm2 : ((Int32.ofInt 7) * prefixSumI32 (fun k => Int32.ofInt (S k j)) n (Nat.le_refl n)).toInt =
          7 * vecSum (fun k => S k j) := by
        rw [int32_mul_no_overflow]
        · rw [h7_toInt, hcs.2]
        · rw [h7_toInt, hcs.2]; unfold InI32Range; omega
      rw [int32_add_no_overflow]
      · rw [hm1, hm2]
      · rw [hm1, hm2]; unfold InI32Range; omega
    rw [int32_mask18, hraw_eq]
    have hUf : (fun k => ((U_rs i k).toNat : Int)) = (fun k => lwrEncapsU A R i k) := funext hU
    rw [hUf]
  -- Final decode step:
  have hDec : ((lwrDecapsEntry_rust U_rs V_rs S32 i j).toNat : Int) =
      lwrDecapsEntry (lwrEncapsU A R) (lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M) S i j := by
    dsimp only [lwrDecapsEntry_rust, lwrDecapsEntry, decodeNibble4q]
    have hV_b : (V_rs i j).toNat ≤ 255 := by
      have : ((V_rs i j).toNat : Int) = lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j := hV
      unfold lwrEncapsV at this
      omega
    have hU2q_b : (lwrDecapsU2q_rust U_rs S32 i j).toNat ≤ 262143 := by
      have : ((lwrDecapsU2q_rust U_rs S32 i j).toNat : Int) = lwrDecapsU2q (lwrEncapsU A R) S i j := hU2q
      unfold lwrDecapsU2q at this
      omega
    have h2048_nat : (2048 : UInt32).toNat = 2048 := rfl
    have h1023_nat : (1023 : UInt32).toNat = 1023 := rfl
    have h2_nat : (2 : UInt32).toNat = 2 := rfl
    have h16384_nat : (16384 : UInt32).toNat = 16384 := rfl
    have hlhs_nat : ((2048 : UInt32) * V_rs i j + (1023 : UInt32)).toNat = 2048 * (V_rs i j).toNat + 1023 := by
      rw [UInt32.toNat_add, UInt32.toNat_mul, h2048_nat, h1023_nat]
      have hm : (2048 * (V_rs i j).toNat) % 2 ^ 32 = 2048 * (V_rs i j).toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      exact Nat.mod_eq_of_lt (by omega)
    have hrhs_nat : ((2 : UInt32) * lwrDecapsU2q_rust U_rs S32 i j).toNat =
        2 * (lwrDecapsU2q_rust U_rs S32 i j).toNat := by
      rw [UInt32.toNat_mul, h2_nat]
      exact Nat.mod_eq_of_lt (by omega)
    have hd4q_eq :
        ((((((2048 : UInt32) * V_rs i j + (1023 : UInt32)) -
          (2 : UInt32) * lwrDecapsU2q_rust U_rs S32 i j) &&& (524287 : UInt32)).toNat : Nat) : Int) =
        (2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
         2 * lwrDecapsU2q (lwrEncapsU A R) S i j) % 524288 := by
      rw [uint32_sub_mask19, hlhs_nat, hrhs_nat]
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, hV, hU2q]
      rfl
    let d4q_u : UInt32 :=
      (((2048 : UInt32) * V_rs i j + (1023 : UInt32)) - (2 : UInt32) * lwrDecapsU2q_rust U_rs S32 i j) &&&
      (524287 : UInt32)
    have hd4q_lt : d4q_u.toNat ≤ 524287 := by
      have h1 : (d4q_u.toNat : Int) =
          (2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
           2 * lwrDecapsU2q (lwrEncapsU A R) S i j) % 524288 := hd4q_eq
      have hlt524 : (2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
          2 * lwrDecapsU2q (lwrEncapsU A R) S i j) % 524288 < 524288 :=
        Int.emod_lt_of_pos _ (by omega)
      omega
    change ((((d4q_u + (16384 : UInt32)) &&& (524287 : UInt32)) >>> (15 : UInt32)).toNat : Int) = _
    rw [uint32_shr15, Int.natCast_ediv, UInt32.toNat_and, UInt32.toNat_add, h16384_nat]
    have hadd_lt : (d4q_u.toNat + 16384) % 2 ^ 32 = d4q_u.toNat + 16384 := Nat.mod_eq_of_lt (by omega)
    rw [hadd_lt]
    have h524 : (524287 : UInt32).toNat = 2 ^ 19 - 1 := rfl
    rw [h524, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, Int.natCast_add]
    have hd4q_cast : (d4q_u.toNat : Int) =
        (2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
         2 * lwrDecapsU2q (lwrEncapsU A R) S i j) % 524288 := hd4q_eq
    rw [hd4q_cast]
    rfl
  refine ⟨⟨hAS_ovf, hRA_ovf, hW_mid_ovf, hU_mid_ovf⟩, hB, hU_full, hW2q, hV, ?_⟩
  rw [hDec]
  exact aliquot_lwr_end_to_end_exact_dfr_zero A S R M hS hR hM i j

/-! ### 5. Pure Signed `Int64` Bitmask/Shift Refinement (`axis5b_kem_design.py` / `dual_cat1_proto.py`) -/

private theorem int64_mask17 (x : Int64) : (x &&& Int64.ofInt 131071).toInt = x.toInt % 131072 :=
  int64_and_mask_eq_emod x 17 (by decide)

private theorem int64_mask18 (x : Int64) : (x &&& Int64.ofInt 262143).toInt = x.toInt % 262144 :=
  int64_and_mask_eq_emod x 18 (by decide)

private theorem int64_mask19 (x : Int64) : (x &&& Int64.ofInt 524287).toInt = x.toInt % 524288 :=
  int64_and_mask_eq_emod x 19 (by decide)

private theorem int64_shr3 (x : Int64) (hx : 0 ≤ x.toInt) : (x >>> Int64.ofInt 3).toInt = x.toInt / 8 :=
  int64_nonneg_shiftRight_eq_ediv x hx 3 (by decide)

private theorem int64_shr10 (x : Int64) (hx : 0 ≤ x.toInt) : (x >>> Int64.ofInt 10).toInt = x.toInt / 1024 :=
  int64_nonneg_shiftRight_eq_ediv x hx 10 (by decide)

private theorem int64_shr15 (x : Int64) (hx : 0 ≤ x.toInt) : (x >>> Int64.ofInt 15).toInt = x.toInt / 32768 :=
  int64_nonneg_shiftRight_eq_ediv x hx 15 (by decide)

/-- Pure `Int64` KeyGen `B` entry matching `axis5b_kem_design.py:491-494`:
    `(acc & 131071) >> 3` (ZERO escapes to unbounded `Int`!). -/
def lwrKeyGenB_i64 {n nA : Nat} (A : Fin n → Fin n → Int64) (S : Fin n → Fin nA → Int64)
    (k : Fin n) (j : Fin nA) : Int64 :=
  let acc := vecDotI64 (A k) (fun t => S t j)
  (acc &&& Int64.ofInt 131071) >>> Int64.ofInt 3

/-- Pure `Int64` Encaps `U` entry matching `axis5b_kem_design.py:507-508`:
    `(acc & 131071) >> 3`. -/
def lwrEncapsU_i64 {n nB : Nat} (A : Fin n → Fin n → Int64) (R : Fin nB → Fin n → Int64)
    (i : Fin nB) (k : Fin n) : Int64 :=
  let acc := vecDotI64 (fun t => A t k) (R i)
  (acc &&& Int64.ofInt 131071) >>> Int64.ofInt 3

/-- Pure `Int64` Encaps `W2q` entry matching `axis5b_kem_design.py:514`:
    `(16 * rb + 7 * cr) & 262143`. -/
def lwrEncapsW2q_i64 {n nA nB : Nat} (B : Fin n → Fin nA → Int64) (R : Fin nB → Fin n → Int64)
    (i : Fin nB) (j : Fin nA) : Int64 :=
  let rb := vecDotI64 (fun k => B k j) (R i)
  let cr := vecSumI64 (R i)
  ((Int64.ofInt 16) * rb + (Int64.ofInt 7) * cr) &&& Int64.ofInt 262143

/-- Pure `Int64` Encaps `V` entry matching `axis5b_kem_design.py:519-521`:
    `((w2q + 16384 * m) & 262143) >> 10`. -/
def lwrEncapsV_i64 {nA nB : Nat} (W2q M : Fin nB → Fin nA → Int64)
    (i : Fin nB) (j : Fin nA) : Int64 :=
  let wEnc := (W2q i j + (Int64.ofInt 16384) * M i j) &&& Int64.ofInt 262143
  wEnc >>> Int64.ofInt 10

/-- Pure `Int64` Decaps `U2q` entry matching `axis5b_kem_design.py:537`:
    `(16 * us + 7 * cs) & 262143`. -/
def lwrDecapsU2q_i64 {n nA nB : Nat} (U : Fin nB → Fin n → Int64) (S : Fin n → Fin nA → Int64)
    (i : Fin nB) (j : Fin nA) : Int64 :=
  let us := vecDotI64 (fun k => U i k) (fun k => S k j)
  let cs := vecSumI64 (fun k => S k j)
  ((Int64.ofInt 16) * us + (Int64.ofInt 7) * cs) &&& Int64.ofInt 262143

/-- Pure `Int64` Decaps entry matching `axis5b_kem_design.py:542-547`:
    `d4q = (2048 * V + 1023 - 2 * u2q) & 524287; ((d4q + 16384) & 524287) >> 15`. -/
def lwrDecapsEntry_i64 {n nA nB : Nat}
    (U : Fin nB → Fin n → Int64) (V : Fin nB → Fin nA → Int64) (S : Fin n → Fin nA → Int64)
    (i : Fin nB) (j : Fin nA) : Int64 :=
  let u2q := lwrDecapsU2q_i64 U S i j
  let d4q := ((Int64.ofInt 2048) * V i j + (Int64.ofInt 1023) - (Int64.ofInt 2) * u2q) &&& Int64.ofInt 524287
  ((d4q + Int64.ofInt 16384) &&& Int64.ofInt 524287) >>> Int64.ofInt 15

/-- **Master Bridge 3B Theorem (Exact Pure-Bitwise Signed `Int64` Overflow-Free Refinement & `DFR = 0`):**
    Proves that the pure fixed-width `Int64` bitwise `&` and `>>` implementation (matching
    `axis5b_kem_design.py` and `dual_cat1_proto.py` (`171-213`) with ZERO unbounded `Int` escapes, including
    signed negative subtraction `2048*V + 1023 - 2*u2q`) never overflows `Int64` at any step
    and recovers `M i j` identically (`DFR = 0`)! -/
theorem aliquot_lwr_i64_refines_zero_dfr {n nA nB : Nat}
    (A : Fin n → Fin n → Int)
    (S : Fin n → Fin nA → Int)
    (R : Fin nB → Fin n → Int)
    (M : Fin nB → Fin nA → Int)
    (hA : ∀ k t, 0 ≤ A k t ∧ A k t ≤ 131071)
    (hS : ∀ j : Fin nA, vecL1 (fun k => S k j) ≤ 548)
    (hR : ∀ i : Fin nB, vecL1 (R i) ≤ 548)
    (hM : ∀ (i : Fin nB) (j : Fin nA), 0 ≤ M i j ∧ M i j ≤ 15)
    (i : Fin nB) (j : Fin nA) :
    let A64 := fun k t => Int64.ofInt (A k t)
    let S64 := fun k c => Int64.ofInt (S k c)
    let R64 := fun r k => Int64.ofInt (R r k)
    let M64 := fun r c => Int64.ofInt (M r c)
    let B64 := lwrKeyGenB_i64 A64 S64
    let U64 := lwrEncapsU_i64 A64 R64
    let W2q64 := lwrEncapsW2q_i64 B64 R64
    let V64 := lwrEncapsV_i64 W2q64 M64;
    (lwrDecapsEntry_i64 U64 V64 S64 i j).toInt = M i j := by
  let A64 := fun k t => Int64.ofInt (A k t)
  let S64 := fun k c => Int64.ofInt (S k c)
  let R64 := fun r k => Int64.ofInt (R r k)
  let M64 := fun r c => Int64.ofInt (M r c)
  let B64 := lwrKeyGenB_i64 A64 S64
  let U64 := lwrEncapsU_i64 A64 R64
  let W2q64 := lwrEncapsW2q_i64 B64 R64
  let V64 := lwrEncapsV_i64 W2q64 M64
  have hB : ∀ k, (B64 k j).toInt = lwrKeyGenB A S k j := by
    intro k
    dsimp only [B64, lwrKeyGenB_i64, lwrKeyGenB, A64, S64]
    have hdot := vecDotI64_no_overflow_and_eq (A k) (fun t => S t j) 131071 548
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t => ⟨by have := (hA k t).1; omega, (hA k t).2⟩) (hS j)
    have hnn : 0 ≤ (vecDotI64 (fun t => Int64.ofInt (A k t)) (fun t => Int64.ofInt (S t j)) &&& Int64.ofInt 131071).toInt := by
      rw [int64_mask17]; omega
    rw [int64_shr3 _ hnn, int64_mask17, hdot.2]
  have hU : ∀ k, (U64 i k).toInt = lwrEncapsU A R i k := by
    intro k
    dsimp only [U64, lwrEncapsU_i64, lwrEncapsU, A64, R64]
    have hdot := vecDotI64_no_overflow_and_eq (fun t => A t k) (R i) 131071 548
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t => ⟨by have := (hA t k).1; omega, (hA t k).2⟩) (hR i)
    have hnn : 0 ≤ (vecDotI64 (fun t => Int64.ofInt (A t k)) (fun t => Int64.ofInt (R i t)) &&& Int64.ofInt 131071).toInt := by
      rw [int64_mask17]; omega
    rw [int64_shr3 _ hnn, int64_mask17, hdot.2, vecDot_comm]
  have hB_eq_ofInt : (fun k => B64 k j) = (fun k => Int64.ofInt (lwrKeyGenB A S k j)) := by
    funext k
    apply Int64.toInt_inj.mp
    rw [hB k, int64_ofInt_toInt]
    unfold lwrKeyGenB InI64Range; omega
  have hU_eq_ofInt : (fun k => U64 i k) = (fun k => Int64.ofInt (lwrEncapsU A R i k)) := by
    funext k
    apply Int64.toInt_inj.mp
    rw [hU k, int64_ofInt_toInt]
    unfold lwrEncapsU InI64Range; omega
  have hB_rng : ∀ k, -16383 ≤ lwrKeyGenB A S k j ∧ lwrKeyGenB A S k j ≤ 16383 := by
    intro k; unfold lwrKeyGenB; omega
  have hU_rng : ∀ k, -16383 ≤ lwrEncapsU A R i k ∧ lwrEncapsU A R i k ≤ 16383 := by
    intro k; unfold lwrEncapsU; omega
  have hW2q : (W2q64 i j).toInt = lwrEncapsW2q (lwrKeyGenB A S) R i j := by
    dsimp only [W2q64, lwrEncapsW2q_i64, lwrEncapsW2q, R64]
    rw [hB_eq_ofInt]
    have hrb := vecDotI64_no_overflow_and_eq (fun k => lwrKeyGenB A S k j) (R i) 16383 548
      (by omega) (by omega) (by omega) (by omega) (by omega) hB_rng (hR i)
    have hcr := vecSumI64_no_overflow_and_eq (R i) 548 (by omega) (by omega) (hR i)
    have hrb_b := holder_linf_l1_bound (fun k => lwrKeyGenB A S k j) (R i) 16383 (by omega) hB_rng
    have hcr_b := vecSum_bound (R i)
    have h16 : (Int64.ofInt 16).toInt = 16 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have h7 : (Int64.ofInt 7).toInt = 7 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have hR_le := hR i
    have hraw :
        ((Int64.ofInt 16) * vecDotI64 (fun k => Int64.ofInt (lwrKeyGenB A S k j)) (fun k => Int64.ofInt (R i k)) +
         (Int64.ofInt 7) * vecSumI64 (fun k => Int64.ofInt (R i k))).toInt =
        16 * vecDot (R i) (fun k => lwrKeyGenB A S k j) + 7 * vecSum (R i) := by
      have hm1 : ((Int64.ofInt 16) * vecDotI64 (fun k => Int64.ofInt (lwrKeyGenB A S k j))
          (fun k => Int64.ofInt (R i k))).toInt = 16 * vecDot (fun k => lwrKeyGenB A S k j) (R i) := by
        rw [int64_mul_no_overflow]
        · rw [h16, hrb.2]
        · rw [h16, hrb.2]; unfold InI64Range; omega
      have hm2 : ((Int64.ofInt 7) * vecSumI64 (fun k => Int64.ofInt (R i k))).toInt = 7 * vecSum (R i) := by
        rw [int64_mul_no_overflow]
        · rw [h7, hcr.2]
        · rw [h7, hcr.2]; unfold InI64Range; omega
      rw [int64_add_no_overflow]
      · rw [hm1, hm2, vecDot_comm]
      · rw [hm1, hm2]; unfold InI64Range; omega
    rw [int64_mask18, hraw]
  have hV : (V64 i j).toInt = lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j := by
    dsimp only [V64, lwrEncapsV_i64, lwrEncapsV, M64]
    have hM_ij := hM i j
    have hW_b : 0 ≤ (W2q64 i j).toInt ∧ (W2q64 i j).toInt ≤ 262143 := by
      rw [hW2q]; unfold lwrEncapsW2q; omega
    have h16384 : (Int64.ofInt 16384).toInt = 16384 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have hM64 : (Int64.ofInt (M i j)).toInt = M i j := int64_ofInt_toInt (by unfold InI64Range; omega)
    have hm : ((Int64.ofInt 16384) * Int64.ofInt (M i j)).toInt = 16384 * M i j := by
      rw [int64_mul_no_overflow]
      · rw [h16384, hM64]
      · rw [h16384, hM64]; unfold InI64Range; omega
    have hsum : (W2q64 i j + (Int64.ofInt 16384) * Int64.ofInt (M i j)).toInt =
        lwrEncapsW2q (lwrKeyGenB A S) R i j + 16384 * M i j := by
      rw [int64_add_no_overflow]
      · rw [hW2q, hm]
      · rw [hm]; unfold InI64Range; omega
    have hnn : 0 ≤ ((W2q64 i j + (Int64.ofInt 16384) * Int64.ofInt (M i j)) &&& Int64.ofInt 262143).toInt := by
      rw [int64_mask18]; omega
    rw [int64_shr10 _ hnn, int64_mask18, hsum]
  have hU2q : (lwrDecapsU2q_i64 U64 S64 i j).toInt = lwrDecapsU2q (lwrEncapsU A R) S i j := by
    dsimp only [lwrDecapsU2q_i64, lwrDecapsU2q, S64]
    rw [hU_eq_ofInt]
    have hus := vecDotI64_no_overflow_and_eq (fun k => lwrEncapsU A R i k) (fun k => S k j) 16383 548
      (by omega) (by omega) (by omega) (by omega) (by omega) hU_rng (hS j)
    have hcs := vecSumI64_no_overflow_and_eq (fun k => S k j) 548 (by omega) (by omega) (hS j)
    have hus_b := holder_linf_l1_bound (fun k => lwrEncapsU A R i k) (fun k => S k j) 16383 (by omega) hU_rng
    have hcs_b := vecSum_bound (fun k => S k j)
    have h16 : (Int64.ofInt 16).toInt = 16 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have h7 : (Int64.ofInt 7).toInt = 7 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have hS_le := hS j
    have hraw :
        ((Int64.ofInt 16) * vecDotI64 (fun k => Int64.ofInt (lwrEncapsU A R i k)) (fun k => Int64.ofInt (S k j)) +
         (Int64.ofInt 7) * vecSumI64 (fun k => Int64.ofInt (S k j))).toInt =
        16 * vecDot (fun k => lwrEncapsU A R i k) (fun k => S k j) + 7 * vecSum (fun k => S k j) := by
      have hm1 : ((Int64.ofInt 16) * vecDotI64 (fun k => Int64.ofInt (lwrEncapsU A R i k))
          (fun k => Int64.ofInt (S k j))).toInt = 16 * vecDot (fun k => lwrEncapsU A R i k) (fun k => S k j) := by
        rw [int64_mul_no_overflow]
        · rw [h16, hus.2]
        · rw [h16, hus.2]; unfold InI64Range; omega
      have hm2 : ((Int64.ofInt 7) * vecSumI64 (fun k => Int64.ofInt (S k j))).toInt =
          7 * vecSum (fun k => S k j) := by
        rw [int64_mul_no_overflow]
        · rw [h7, hcs.2]
        · rw [h7, hcs.2]; unfold InI64Range; omega
      rw [int64_add_no_overflow]
      · rw [hm1, hm2]
      · rw [hm1, hm2]; unfold InI64Range; omega
    rw [int64_mask18, hraw]
  -- Final decode step in pure bitwise `Int64`:
  have hDec : (lwrDecapsEntry_i64 U64 V64 S64 i j).toInt =
      lwrDecapsEntry (lwrEncapsU A R) (lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M) S i j := by
    dsimp only [lwrDecapsEntry_i64, lwrDecapsEntry, decodeNibble4q]
    have hV_b : 0 ≤ (V64 i j).toInt ∧ (V64 i j).toInt ≤ 255 := by
      rw [hV]; unfold lwrEncapsV; omega
    have hU2q_b : 0 ≤ (lwrDecapsU2q_i64 U64 S64 i j).toInt ∧ (lwrDecapsU2q_i64 U64 S64 i j).toInt ≤ 262143 := by
      rw [hU2q]; unfold lwrDecapsU2q; omega
    have h2048 : (Int64.ofInt 2048).toInt = 2048 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have h1023 : (Int64.ofInt 1023).toInt = 1023 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have h2 : (Int64.ofInt 2).toInt = 2 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have h16384 : (Int64.ofInt 16384).toInt = 16384 := int64_ofInt_toInt (by unfold InI64Range; omega)
    have hmV : ((Int64.ofInt 2048) * V64 i j).toInt = 2048 * (V64 i j).toInt := by
      rw [int64_mul_no_overflow]
      · rw [h2048]
      · rw [h2048]; unfold InI64Range; omega
    have hlhs : ((Int64.ofInt 2048) * V64 i j + Int64.ofInt 1023).toInt = 2048 * (V64 i j).toInt + 1023 := by
      rw [int64_add_no_overflow]
      · rw [hmV, h1023]
      · rw [hmV, h1023]; unfold InI64Range; omega
    have hrhs : ((Int64.ofInt 2) * lwrDecapsU2q_i64 U64 S64 i j).toInt =
        2 * (lwrDecapsU2q_i64 U64 S64 i j).toInt := by
      rw [int64_mul_no_overflow]
      · rw [h2]
      · rw [h2]; unfold InI64Range; omega
    have hdiff : ((Int64.ofInt 2048) * V64 i j + Int64.ofInt 1023 -
        (Int64.ofInt 2) * lwrDecapsU2q_i64 U64 S64 i j).toInt =
        2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
        2 * lwrDecapsU2q (lwrEncapsU A R) S i j := by
      rw [int64_sub_no_overflow]
      · rw [hlhs, hrhs, hV, hU2q]
      · rw [hlhs, hrhs]; unfold InI64Range; omega
    let d4q64 : Int64 :=
      ((Int64.ofInt 2048) * V64 i j + Int64.ofInt 1023 - (Int64.ofInt 2) * lwrDecapsU2q_i64 U64 S64 i j) &&&
      Int64.ofInt 524287
    have hd4q : d4q64.toInt =
        (2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
         2 * lwrDecapsU2q (lwrEncapsU A R) S i j) % 524288 := by
      dsimp only [d4q64]
      rw [int64_mask19, hdiff]
    have hshift : (d4q64 + Int64.ofInt 16384).toInt =
        (2048 * lwrEncapsV (lwrEncapsW2q (lwrKeyGenB A S) R) M i j + 1023 -
         2 * lwrDecapsU2q (lwrEncapsU A R) S i j) % 524288 + 16384 := by
      rw [int64_add_no_overflow]
      · rw [hd4q, h16384]
      · rw [hd4q, h16384]; unfold InI64Range; omega
    have hnn : 0 ≤ ((d4q64 + Int64.ofInt 16384) &&& Int64.ofInt 524287).toInt := by
      rw [int64_mask19]; omega
    change (((d4q64 + Int64.ofInt 16384) &&& Int64.ofInt 524287) >>> Int64.ofInt 15).toInt = _
    rw [int64_shr15 _ hnn, int64_mask19, hshift]
  dsimp only
  rw [hDec]
  exact aliquot_lwr_end_to_end_exact_dfr_zero A S R M hS hR hM i j

/-- **Corollary (`Aliquot-v6-Dual-Cat1` `6 × 6` Tail-Padding Nibble Zero Check):**
    At all 4 padding slots `idx ∈ {32, 33, 34, 35}` where `M i j = 0`, concrete Rust `i32`/`u32`
    decryption returns `0` identically (`tail_or = 0 ⟹ ct_eq_u8(tail_or, 0) = 0xFF`). -/
theorem aliquot_v6_cat1_tail_padding_zero_rust {n nA nB : Nat}
    (A : Fin n → Fin n → Int)
    (S : Fin n → Fin nA → Int)
    (R : Fin nB → Fin n → Int)
    (M : Fin nB → Fin nA → Int)
    (hA : ∀ k t, 0 ≤ A k t ∧ A k t ≤ 131071)
    (hS : ∀ j : Fin nA, vecL1 (fun k => S k j) ≤ 548)
    (hR : ∀ i : Fin nB, vecL1 (R i) ≤ 548)
    (hM : ∀ (i : Fin nB) (j : Fin nA), 0 ≤ M i j ∧ M i j ≤ 15)
    (i : Fin nB) (j : Fin nA) (hpad : M i j = 0) :
    let A32 := fun k t => Int32.ofInt (A k t)
    let S32 := fun k c => Int32.ofInt (S k c)
    let R32 := fun r k => Int32.ofInt (R r k)
    let M32 := fun r c => UInt32.ofNat (M r c).toNat
    let B_rs := lwrKeyGenB_rust A32 S32
    let U_rs := lwrEncapsU_rust A32 R32
    let W2q_rs := lwrEncapsW2q_rust B_rs R32
    let V_rs := lwrEncapsV_rust W2q_rs M32;
    lwrDecapsEntry_rust U_rs V_rs S32 i j = (0 : UInt32) := by
  have h := (aliquot_lwr_rust_i32_u32_refines_zero_dfr A S R M hA hS hR hM i j).2.2.2.2.2
  rw [hpad] at h
  have hnat : (lwrDecapsEntry_rust
      (lwrEncapsU_rust (fun k t => Int32.ofInt (A k t)) (fun r k => Int32.ofInt (R r k)))
      (lwrEncapsV_rust
        (lwrEncapsW2q_rust
          (lwrKeyGenB_rust (fun k t => Int32.ofInt (A k t)) (fun k c => Int32.ofInt (S k c)))
          (fun r k => Int32.ofInt (R r k)))
        (fun r c => UInt32.ofNat (M r c).toNat))
      (fun k c => Int32.ofInt (S k c)) i j).toNat = 0 := by omega
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

end InkPoolProofs.Bridge3LwrMachineRefinement

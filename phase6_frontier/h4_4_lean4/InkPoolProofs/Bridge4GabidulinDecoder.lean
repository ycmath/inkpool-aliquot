/-
  InkPool / Aliquot Phase 6 — Track H4.4 Implementation Bridge 4
  Module: InkPoolProofs.Bridge4GabidulinDecoder

  Machine-checked bridge connecting the concrete 256-way bit-sliced Karatsuba
  Kötter–Loidreau Gabidulin decoder (`gabidulin_bitsliced_ct.rs`, `[150, 2], t = 74` over
  `GF(2^{151})` [`0x9`], `[168, 2], t = 83` over `GF(2^{173})` [`0x125`], and `[30, 9], t = 10`
  over `GF(2^{31})` [`0x9`]) directly to the abstract MRD unique-decoding guarantee
  `AliquotZeroDFR.gabidulin_unique_decoding_zero_dfr`:

  1. **Bit-Sliced `Lane4` 256-Slot Non-Overlap & `lane4_shl2` Specification:**
     Proves that whenever `2 * k_g + 3 * t < 256` (certified for `[150, 2], t = 74` [`226 < 256`],
     `[168, 2], t = 83` [`253 < 256`], and `[30, 9], t = 10` [`48 < 256`]), the interleaved
     even `v`-slots, odd `n`-slots, and upper `u`-slots are strictly disjoint across every
     iteration `i < k_g + 2*t`, and the 4-word `UInt64` shift `lane4_shl2` shifts every bit
     by exact offset `+2` across word boundaries.
  2. **Bit-Sliced Karatsuba Exactness & Kernel-Verified `GF(2^{151})` / `GF(2^{173})` Frobenius Order:**
     Proves split-at-`h` characteristic-2 Karatsuba recombination equals schoolbook `𝔽₂[X]`
     polynomial multiplication for ALL `h ≥ 1` (covering all 4 Karatsuba levels `5→160` & `6→192`),
     and kernel-certifies (`decide`, zero `native_decide`) Frobenius order `X^{2^m} ≡ X` for
     `GF(2^{31})/0x9`, `GF(2^{151})/0x9`, and `GF(2^{173})/0x125` plus exact inverse Frobenius
     shift `t + ((m - t % m) % m) ≡ 0 (mod m)`.
  3. **First-Principles Construction of `AliquotZeroDFR.IsMRDCode` for Gabidulin Codes:**
     Develops Ore linearized polynomials over any `[IsCharTwoField F]`, proves the fundamental
     root-space bound (`linPoly_zero_of_indep_roots`) and subspace annihilator construction
     (`exists_subspace_annihilator`), and discharges `AliquotZeroDFR.IsMRDCode N K (GabidulinCode g K)`!
  4. **Concrete Kötter–Loidreau Decoder Correctness & End-to-End MRD Unique-Decoding Bridge:**
     Proves the exact 2-generator Kötter–Loidreau loop invariant (`HasLeadingN d0 P0 ∧ HasLeadingV d1 P1`
     + vanishing discrepancies), key-equation uniqueness (`N_win = V_win ∘ M ∧ V_win ≠ 0`),
     `t`-pass Frobenius left-shift degree normalization (`V'[t] ≠ 0`), exact Ore `q`-division
     back-substitution (`M̂ = M`), the end-to-end bridge to `AliquotZeroDFR.gabidulin_unique_decoding_zero_dfr`
     & `aliquot_rank_v5_error_subspace_bound`, and the `Aliquot-v6-Dual-Cat1` `K = 1 ↪ [150, 2]`
     subcode embedding!
-/

import InkPoolProofs.NybergAndTensor
import InkPoolProofs.AliquotZeroDFR
import InkPoolProofs.Bridge4FrobOrder

namespace InkPoolProofs.Bridge4GabidulinDecoder

open InkPoolProofs.NybergAndTensor
open InkPoolProofs.AliquotZeroDFR
open InkPoolProofs.Bridge4FrobOrder

/-! ## Part 1: Concrete 256-Way `Lane4` Bit-Sliced Slot Disjointness & `lane4_shl2` Spec -/

/-- Interleaved `Lane4` slot assignments from `gabidulin_bitsliced_ct.rs:8-14`. -/
def vSlot (a : Nat) : Nat := 2 * a
def nSlot (b : Nat) : Nat := 2 * b + 1
def uSlot (rUsed j : Nat) : Nat := (256 - rUsed) + j

theorem vSlot_ne_nSlot (a b : Nat) : vSlot a ≠ nSlot b := by
  unfold vSlot nSlot; omega

/-- **Theorem (General `Lane4` 256-Slot Strict Non-Overlap Invariant — `gabidulin_bitsliced_ct.rs:532-545`):**
    For ANY Gabidulin `[n_g, k_g]` parameters with `k_g ≥ 1` and radius `t` satisfying the tight
    closed-form capacity bound `2 * k_g + 3 * t < 256`:
    - `r_used = k_g + 2 * t ≤ 256`, `v_len = t + 1`, `n_len = k_g + t`, `u_off = 256 - r_used`;
    - At EVERY iteration `i < r_used`, ALL active `v`-slots (`2*a`, `a < min (i + 2) v_len`),
      ALL active `n`-slots (`2*b + 1`, `b < min (i + 2) n_len`), and ALL remaining `u`-slots
      (`u_off + j`, `i + 1 ≤ j < r_used`) are strictly disjoint and lie in `[0, 256)`! -/
theorem lane4_interleaved_slot_disjointness (k_g t : Nat) (hk : 1 ≤ k_g)
    (hcap : 2 * k_g + 3 * t < 256) :
    let r_used := k_g + 2 * t
    let v_len := t + 1
    let n_len := k_g + t
    let u_off := 256 - r_used;
    r_used ≤ 256 ∧
    ∀ i : Nat, i < r_used →
      let lv_next := min (i + 2) v_len
      let ln_next := min (i + 2) n_len
      let max_vn_slot := max (2 * (lv_next - 1)) (2 * (ln_next - 1) + 1);
      max_vn_slot < u_off + i + 1 ∧ u_off + i + 1 ≤ 256 ∧
      (∀ a b j : Nat, a < lv_next → b < ln_next → i + 1 ≤ j → j < r_used →
        vSlot a ≠ nSlot b ∧ vSlot a < uSlot r_used j ∧ nSlot b < uSlot r_used j ∧
        uSlot r_used j < 256) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  intro i hi
  have hmax : max (2 * (min (i + 2) (t + 1) - 1)) (2 * (min (i + 2) (k_g + t) - 1) + 1) <
      (256 - (k_g + 2 * t)) + i + 1 := by
    omega
  refine ⟨hmax, by omega, ?_⟩
  intro a b j ha hb hjlo hjhi
  unfold vSlot nSlot uSlot
  omega

/-- **Concrete Production Profile `Lane4` Certification (`[150, 2], t = 74`, `[168, 2], t = 83`, `[30, 9], t = 10`):**
    Certifies `226 < 256`, `253 < 256`, and `48 < 256` (zero slot collision at every iteration). -/
theorem lane4_all_production_profiles_disjoint :
    (2 * 2 + 3 * 74 = 226 ∧ 226 < 256 ∧ (150 - 2) / 2 = 74) ∧
    (2 * 2 + 3 * 83 = 253 ∧ 253 < 256 ∧ (168 - 2) / 2 = 83) ∧
    (2 * 9 + 3 * 10 = 48 ∧ 48 < 256 ∧ (30 - 9) / 2 = 10) := by
  decide

/-- Concrete 256-bit `Lane4([u64; 4])` representation (`gabidulin_bitsliced_ct.rs:32-39`). -/
structure Lane4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

/-- Exact `lane4_shl2` from `gabidulin_bitsliced_ct.rs:32-39`. -/
def lane4Shl2 (x : Lane4) : Lane4 :=
  { w0 := x.w0 <<< (2 : UInt64)
    w1 := (x.w1 <<< (2 : UInt64)) ||| (x.w0 >>> (62 : UInt64))
    w2 := (x.w2 <<< (2 : UInt64)) ||| (x.w1 >>> (62 : UInt64))
    w3 := (x.w3 <<< (2 : UInt64)) ||| (x.w2 >>> (62 : UInt64)) }

/-- Bit extraction at slot `s : Fin 256` (`word = s / 64`, `bit = s % 64`). -/
def lane4GetBit (x : Lane4) (s : Fin 256) : Bool :=
  let w :=
    match s.val / 64 with
    | 0 => x.w0
    | 1 => x.w1
    | 2 => x.w2
    | _ => x.w3
  w.toBitVec.getLsbD (s.val % 64)

private theorem u64_shl2_bit (w : UInt64) (b : Nat) (hb : b < 64) :
    (w <<< (2 : UInt64)).toBitVec.getLsbD b =
      if b < 2 then false else w.toBitVec.getLsbD (b - 2) := by
  have h1 : (w <<< (2 : UInt64)).toBitVec = w.toBitVec <<< (2 : Nat) := by
    rw [UInt64.toBitVec_shiftLeft]
    rfl
  rw [h1, BitVec.getLsbD_shiftLeft]
  by_cases hlt : b < 2
  · simp [hlt]
  · have hge : ¬ (b < 2) := hlt
    simp [hge, hb]

private theorem ite_pos' {P : Prop} [Decidable P] {α : Type _} (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_neg' {P : Prop} [Decidable P] {α : Type _} (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

private theorem u64_shr62_bit (w : UInt64) (b : Nat) (_hb : b < 64) :
    (w >>> (62 : UInt64)).toBitVec.getLsbD b =
      if b < 2 then w.toBitVec.getLsbD (62 + b) else false := by
  have h1 : (w >>> (62 : UInt64)).toBitVec = w.toBitVec >>> (62 : Nat) := by
    rw [UInt64.toBitVec_shiftRight]
    rfl
  rw [h1, BitVec.getLsbD_ushiftRight]
  by_cases hlt : b < 2
  · have heq : 62 + b = b + 62 := by omega
    simp only [hlt, ↓reduceIte, heq]
  · have hge : 64 ≤ 62 + b := by omega
    have hfalse : w.toBitVec.getLsbD (62 + b) = false := by
      have hlt2 : w.toBitVec.toNat < 2 ^ (62 + b) :=
        Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hge)
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt2]
      rfl
    rw [ite_neg' hlt, hfalse]

/-- **Theorem (Bit-Exact `lane4_shl2` Cross-Word Shift Specification — `gabidulin_bitsliced_ct.rs:32-39`):**
    For EVERY `Lane4` value `x` and EVERY slot `s ∈ Fin 256`, `lane4Shl2 x` shifts slot `s - 2`
    into slot `s` (shifting `v[a]` at `2*a` to `v[a+1]` at `2*(a+1)` and `n[b]` at `2*b+1` to
    `n[b+1]` at `2*(b+1)+1`), zeroing slots `0` and `1`! -/
theorem lane4Shl2_getBit_spec (x : Lane4) (s : Fin 256) :
    lane4GetBit (lane4Shl2 x) s =
      if h : s.val < 2 then false else lane4GetBit x ⟨s.val - 2, by omega⟩ := by
  unfold lane4GetBit lane4Shl2
  have hs : s.val < 256 := s.isLt
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with hq0 | hq1 | hq2 | hq3
  · simp only [hq0]
    rw [u64_shl2_bit x.w0 (s.val % 64) (Nat.mod_lt _ (by decide))]
    by_cases hlt : s.val < 2
    · have hm : s.val % 64 < 2 := by omega
      simp [hlt, hm]
    · have hm : ¬ s.val % 64 < 2 := by omega
      have hq' : (s.val - 2) / 64 = 0 := by omega
      have hr' : (s.val - 2) % 64 = s.val % 64 - 2 := by omega
      simp [hlt, hm, hq', hr']
  · have hnot2 : ¬ s.val < 2 := by omega
    simp only [hq1, hnot2, ↓reduceDIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
    rw [u64_shl2_bit x.w1 (s.val % 64) (Nat.mod_lt _ (by decide)),
        u64_shr62_bit x.w0 (s.val % 64) (Nat.mod_lt _ (by decide))]
    by_cases hm : s.val % 64 < 2
    · have hq' : (s.val - 2) / 64 = 0 := by omega
      have hr' : (s.val - 2) % 64 = 62 + s.val % 64 := by omega
      simp [hm, hq', hr']
    · have hq' : (s.val - 2) / 64 = 1 := by omega
      have hr' : (s.val - 2) % 64 = s.val % 64 - 2 := by omega
      simp [hm, hq', hr']
  · have hnot2 : ¬ s.val < 2 := by omega
    simp only [hq2, hnot2, ↓reduceDIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
    rw [u64_shl2_bit x.w2 (s.val % 64) (Nat.mod_lt _ (by decide)),
        u64_shr62_bit x.w1 (s.val % 64) (Nat.mod_lt _ (by decide))]
    by_cases hm : s.val % 64 < 2
    · have hq' : (s.val - 2) / 64 = 1 := by omega
      have hr' : (s.val - 2) % 64 = 62 + s.val % 64 := by omega
      simp [hm, hq', hr']
    · have hq' : (s.val - 2) / 64 = 2 := by omega
      have hr' : (s.val - 2) % 64 = s.val % 64 - 2 := by omega
      simp [hm, hq', hr']
  · have hnot2 : ¬ s.val < 2 := by omega
    simp only [hq3, hnot2, ↓reduceDIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
    rw [u64_shl2_bit x.w3 (s.val % 64) (Nat.mod_lt _ (by decide)),
        u64_shr62_bit x.w2 (s.val % 64) (Nat.mod_lt _ (by decide))]
    by_cases hm : s.val % 64 < 2
    · have hq' : (s.val - 2) / 64 = 2 := by omega
      have hr' : (s.val - 2) % 64 = 62 + s.val % 64 := by omega
      simp [hm, hq', hr']
    · have hq' : (s.val - 2) / 64 = 3 := by omega
      have hr' : (s.val - 2) % 64 = s.val % 64 - 2 := by omega
      simp [hm, hq', hr']

/-! ## Part 2: Bit-Sliced Karatsuba Equivalence & Kernel-Certified `GF(2^{151})` / `GF(2^{173})` Frobenius Order -/

/-- Exact `𝔽₂` XOR-sum over `{0, ..., n - 1}`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

private theorem xorRange_zero (n : Nat) (f : Nat → Bool) (hf : ∀ i, i < n → f i = false) :
    xorRange n f = false := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, hf m (Nat.lt_succ_self m), ih (fun i hi => hf i (by omega))]
      rfl

private theorem xorRange_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, h m (Nat.lt_succ_self m), ih (fun i hi => h i (by omega))]

private theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, ih]
      cases xorRange m f <;> cases xorRange m g <;> cases f m <;> cases g m <;> rfl

private theorem xorRange_add (m n : Nat) (f : Nat → Bool) :
    xorRange (m + n) f = xor (xorRange m f) (xorRange n (fun i => f (m + i))) := by
  induction n with
  | zero => simp [xorRange]
  | succ k ih =>
      have h : m + (k + 1) = (m + k) + 1 := by omega
      rw [h, xorRange, xorRange, ih]
      cases xorRange m f <;> cases xorRange k (fun i => f (m + i)) <;> cases f (m + k) <;> rfl

/-- Schoolbook `𝔽₂[X]` polynomial multiplication coefficient `k` of `a[0..n) * b[0..n)`. -/
def f2PolyMul (a b : Nat → Bool) (n k : Nat) : Bool :=
  xorRange n (fun i => if i ≤ k ∧ k - i < n then a i && b (k - i) else false)

/-- Split-at-`h` Karatsuba recombination matching `karat10_arr`, `karat12_arr`, `def_karat_fixed!`,
    and `bs_poly_mul_karatsuba_xor` (`gabidulin_bitsliced_ct.rs:106-367`). -/
def karatsubaCombine (h : Nat) (z0 z1 z2 : Nat → Bool) (k : Nat) : Bool :=
  let t0 := if k < 2 * h then z0 k else false
  let t1 := if h ≤ k ∧ k < 3 * h then xor (xor (z1 (k - h)) (z0 (k - h))) (z2 (k - h)) else false
  let t2 := if 2 * h ≤ k then z2 (k - 2 * h) else false
  xor (xor t0 t1) t2

/-- **Theorem (Bit-Sliced Karatsuba Polynomial Multiplication Exactness — All 4 Levels `5→160` & `6→192`):**
    For EVERY half-width `h ≥ 1`, EVERY bit-plane pair `(a, b)` at ANY slot `s ∈ Fin 256`, and EVERY
    output degree `k`, Karatsuba recombination over `𝔽₂` equals the exact schoolbook product
    `f2PolyMul a b (2 * h) k`! -/
theorem karatsuba_split_exact_f2 (h : Nat) (a b : Nat → Bool) (k : Nat) :
    let a0 := fun i => a i
    let a1 := fun i => a (h + i)
    let b0 := fun i => b i
    let b1 := fun i => b (h + i)
    let z0 := f2PolyMul a0 b0 h
    let z2 := f2PolyMul a1 b1 h
    let z1 := f2PolyMul (fun i => xor (a0 i) (a1 i)) (fun i => xor (b0 i) (b1 i)) h;
    karatsubaCombine h z0 z1 z2 k = f2PolyMul a b (2 * h) k := by
  dsimp only [karatsubaCombine, f2PolyMul]
  have h2h : 2 * h = h + h := by omega
  rw [h2h, xorRange_add h h]
  -- Expand the middle cross-term `z1 r ⊕ z0 r ⊕ z2 r = ∑_{i < h} (a0 i && b1 (r - i)) ⊕ (a1 i && b0 (r - i))`:
  have hmid : ∀ r : Nat,
      xor (xor
        (xorRange h fun i => if i ≤ r ∧ r - i < h then xor (a i) (a (h + i)) && xor (b (r - i)) (b (h + (r - i))) else false)
        (xorRange h fun i => if i ≤ r ∧ r - i < h then a i && b (r - i) else false))
        (xorRange h fun i => if i ≤ r ∧ r - i < h then a (h + i) && b (h + (r - i)) else false) =
      xor
        (xorRange h fun i => if i ≤ r ∧ r - i < h then a i && b (h + (r - i)) else false)
        (xorRange h fun i => if i ≤ r ∧ r - i < h then a (h + i) && b (r - i) else false) := by
    intro r
    rw [← xorRange_xor, ← xorRange_xor, ← xorRange_xor]
    apply xorRange_congr
    intro i _
    by_cases hc : i ≤ r ∧ r - i < h
    · simp only [hc]
      cases a i <;> cases a (h + i) <;> cases b (r - i) <;> cases b (h + (r - i)) <;> rfl
    · simp [hc]
  -- Split LHS sums over `i < h` into `b`-low (`k - i < h`) vs `b`-high (`h ≤ k - i < 2*h`):
  have hL_split :
      (xorRange h fun i => if i ≤ k ∧ k - i < h + h then a i && b (k - i) else false) =
      xor
        (xorRange h fun i => if i ≤ k ∧ k - i < h then a i && b (k - i) else false)
        (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a i && b (h + (k - h - i)) else false) := by
    rw [← xorRange_xor]
    apply xorRange_congr
    intro i hi
    by_cases c1 : i ≤ k ∧ k - i < h
    · have c_tot : i ≤ k ∧ k - i < h + h := ⟨c1.1, by omega⟩
      have c2 : ¬ (h ≤ k ∧ i ≤ k - h ∧ k - h - i < h) := by omega
      rw [ite_pos' c_tot, ite_pos' c1, ite_neg' c2, Bool.xor_false]
    · by_cases c2 : h ≤ k ∧ i ≤ k - h ∧ k - h - i < h
      · have c_tot : i ≤ k ∧ k - i < h + h := ⟨by omega, by omega⟩
        have heq : h + (k - h - i) = k - i := by omega
        rw [ite_pos' c_tot, ite_neg' c1, ite_pos' c2, heq, Bool.false_xor]
      · have c_tot : ¬ (i ≤ k ∧ k - i < h + h) := by omega
        rw [ite_neg' c_tot, ite_neg' c1, ite_neg' c2]; rfl
  have hR_split :
      (xorRange h fun i => if h + i ≤ k ∧ k - (h + i) < h + h then a (h + i) && b (k - (h + i)) else false) =
      xor
        (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a (h + i) && b (k - h - i) else false)
        (xorRange h fun i => if 2 * h ≤ k ∧ i ≤ k - 2 * h ∧ k - 2 * h - i < h then a (h + i) && b (h + (k - 2 * h - i)) else false) := by
    rw [← xorRange_xor]
    apply xorRange_congr
    intro i hi
    by_cases c1 : h ≤ k ∧ i ≤ k - h ∧ k - h - i < h
    · have c_tot : h + i ≤ k ∧ k - (h + i) < h + h := ⟨by omega, by omega⟩
      have c2 : ¬ (2 * h ≤ k ∧ i ≤ k - 2 * h ∧ k - 2 * h - i < h) := by omega
      have heq : k - (h + i) = k - h - i := by omega
      rw [ite_pos' c_tot, ite_pos' c1, ite_neg' c2, heq, Bool.xor_false]
    · by_cases c2 : 2 * h ≤ k ∧ i ≤ k - 2 * h ∧ k - 2 * h - i < h
      · have c_tot : h + i ≤ k ∧ k - (h + i) < h + h := ⟨by omega, by omega⟩
        have heq : k - (h + i) = h + (k - 2 * h - i) := by omega
        rw [ite_pos' c_tot, ite_neg' c1, ite_pos' c2, heq, Bool.false_xor]
      · have c_tot : ¬ (h + i ≤ k ∧ k - (h + i) < h + h) := by omega
        rw [ite_neg' c_tot, ite_neg' c1, ite_neg' c2]; rfl
  rw [hL_split, hR_split]
  -- Simplify each of the 3 pieces of `karatsubaCombine`:
  have ht0 :
      (if k < h + h then xorRange h fun i => if i ≤ k ∧ k - i < h then a i && b (k - i) else false else false) =
      (xorRange h fun i => if i ≤ k ∧ k - i < h then a i && b (k - i) else false) := by
    by_cases hk : k < h + h
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      symm
      apply xorRange_zero
      intro i hi
      have hnot : ¬ (i ≤ k ∧ k - i < h) := by omega
      rw [ite_neg' hnot]
  have ht1 :
      (if h ≤ k ∧ k < 3 * h then
        xor (xor
          (xorRange h fun i => if i ≤ k - h ∧ k - h - i < h then xor (a i) (a (h + i)) && xor (b (k - h - i)) (b (h + (k - h - i))) else false)
          (xorRange h fun i => if i ≤ k - h ∧ k - h - i < h then a i && b (k - h - i) else false))
          (xorRange h fun i => if i ≤ k - h ∧ k - h - i < h then a (h + i) && b (h + (k - h - i)) else false)
      else false) =
      xor
        (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a i && b (h + (k - h - i)) else false)
        (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a (h + i) && b (k - h - i) else false) := by
    by_cases hk : h ≤ k ∧ k < 3 * h
    · simp only [hk, ↓reduceIte, true_and]
      exact hmid (k - h)
    · simp only [hk, ↓reduceIte]
      symm
      have hz1 : (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a i && b (h + (k - h - i)) else false) = false := by
        apply xorRange_zero
        intro i hi
        have hnot : ¬ (h ≤ k ∧ i ≤ k - h ∧ k - h - i < h) := by omega
        rw [ite_neg' hnot]
      have hz2 : (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a (h + i) && b (k - h - i) else false) = false := by
        apply xorRange_zero
        intro i hi
        have hnot : ¬ (h ≤ k ∧ i ≤ k - h ∧ k - h - i < h) := by omega
        rw [ite_neg' hnot]
      rw [hz1, hz2]; rfl
  have ht2 :
      (if h + h ≤ k then xorRange h fun i => if i ≤ k - (h + h) ∧ k - (h + h) - i < h then a (h + i) && b (h + (k - (h + h) - i)) else false else false) =
      (xorRange h fun i => if 2 * h ≤ k ∧ i ≤ k - 2 * h ∧ k - 2 * h - i < h then a (h + i) && b (h + (k - 2 * h - i)) else false) := by
    by_cases hk : h + h ≤ k
    · have hk2 : 2 * h ≤ k := by omega
      simp only [hk, hk2, ↓reduceIte, true_and]
      apply xorRange_congr; intro i _
      have heq : h + h = 2 * h := by omega
      rw [heq]
    · have hk2 : ¬ 2 * h ≤ k := by omega
      simp only [hk, hk2, ↓reduceIte, false_and]
      symm; exact xorRange_zero h _ (fun _ _ => rfl)
  rw [ht0, ht1, ht2]
  generalize (xorRange h fun i => if i ≤ k ∧ k - i < h then a i && b (k - i) else false) = x0
  generalize (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a i && b (h + (k - h - i)) else false) = x1
  generalize (xorRange h fun i => if h ≤ k ∧ i ≤ k - h ∧ k - h - i < h then a (h + i) && b (k - h - i) else false) = x2
  generalize (xorRange h fun i => if 2 * h ≤ k ∧ i ≤ k - 2 * h ∧ k - 2 * h - i < h then a (h + i) && b (h + (k - 2 * h - i)) else false) = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-- Zero-padding equivalence (`gabidulin_bitsliced_ct.rs:419-441`): padding `M = 151` to `160`
    (`karat160_arr`) or `M = 173` to `192` (`karat192_arr`) preserves `f2PolyMul` bit-for-bit! -/
theorem f2PolyMul_zero_pad (a b : Nat → Bool) {M N : Nat} (hMN : M ≤ N)
    (ha : ∀ i, M ≤ i → a i = false) (hb : ∀ j, M ≤ j → b j = false) (k : Nat) :
    f2PolyMul a b N k = f2PolyMul a b M k := by
  unfold f2PolyMul
  have hsplit : N = M + (N - M) := by omega
  rw [hsplit, xorRange_add M (N - M)]
  have htail : xorRange (N - M) (fun i =>
      if M + i ≤ k ∧ k - (M + i) < M + (N - M) then a (M + i) && b (k - (M + i)) else false) = false := by
    apply xorRange_zero
    intro i _
    rw [ha (M + i) (by omega)]
    split <;> rfl
  rw [htail, Bool.xor_false]
  apply xorRange_congr
  intro i hi
  by_cases h1 : i ≤ k ∧ k - i < M
  · have h2 : i ≤ k ∧ k - i < M + (N - M) := ⟨h1.1, by omega⟩
    rw [ite_pos' h1, ite_pos' h2]
  · rw [ite_neg' h1]
    by_cases h2 : i ≤ k ∧ k - i < M + (N - M)
    · have hge : M ≤ k - i := by omega
      rw [ite_pos' h2, hb (k - i) hge, Bool.and_false]
    · rw [ite_neg' h2]

/-- General split `(lo, hi)` (`lo ≤ hi`, covering odd `M = 31` in `bs_poly_mul_karatsuba_xor`,
    `gabidulin_bitsliced_ct.rs:293-367`) Karatsuba recombination over `𝔽₂`. -/
def karatsubaCombineGeneral (lo hi : Nat) (z0 z1 z2 : Nat → Bool) (k : Nat) : Bool :=
  let t0 := if k < 2 * lo then z0 k else false
  let t1 :=
    if lo ≤ k ∧ k < lo + 2 * hi then
      let m0 := if k - lo < 2 * lo then z0 (k - lo) else false
      xor (xor (z1 (k - lo)) (z2 (k - lo))) m0
    else false
  let t2 := if 2 * lo ≤ k then z2 (k - 2 * lo) else false
  xor (xor t0 t1) t2

/-- **Theorem (General Even/Odd Split Karatsuba Exactness — `bs_poly_mul_karatsuba_xor`, `M = 31, 151, 173`):**
    For EVERY split `lo ≤ hi` (including odd `n = 2*lo + 1`), zero-extending `(a0, b0)` from `lo` to `hi`
    and applying `karatsubaCombineGeneral lo hi` equals exact `f2PolyMul a b (lo + hi) k`! -/
theorem karatsuba_split_general_exact_f2 (lo hi : Nat) (hle : lo ≤ hi) (a b : Nat → Bool) (k : Nat) :
    let a0 := fun i => if i < lo then a i else false
    let a1 := fun i => a (lo + i)
    let b0 := fun i => if i < lo then b i else false
    let b1 := fun i => b (lo + i)
    let z0 := f2PolyMul a0 b0 lo
    let z2 := f2PolyMul a1 b1 hi
    let z1 := f2PolyMul (fun i => xor (a0 i) (a1 i)) (fun i => xor (b0 i) (b1 i)) hi;
    karatsubaCombineGeneral lo hi z0 z1 z2 k = f2PolyMul a b (lo + hi) k := by
  dsimp only [karatsubaCombineGeneral]
  have hz0_ext : ∀ r, f2PolyMul (fun i => if i < lo then a i else false)
      (fun i => if i < lo then b i else false) hi r =
      f2PolyMul (fun i => if i < lo then a i else false)
      (fun i => if i < lo then b i else false) lo r := by
    intro r
    exact f2PolyMul_zero_pad _ _ hle (fun i hi' => by simp [show ¬ i < lo by omega])
      (fun j hj' => by simp [show ¬ j < lo by omega]) r
  have hz0_zero_hi : ∀ r, 2 * lo ≤ r →
      f2PolyMul (fun i => if i < lo then a i else false)
      (fun i => if i < lo then b i else false) lo r = false := by
    intro r hr
    unfold f2PolyMul
    apply xorRange_zero
    intro i hi'
    have hnot : ¬ (i ≤ r ∧ r - i < lo) := by omega
    rw [ite_neg' hnot]
  -- Rewrite via `f2PolyMul_zero_pad` to the `2 * hi` even-split problem on `aExt, bExt`:
  let aExt : Nat → Bool := fun idx =>
    if idx < lo then a idx else if hi ≤ idx then a (lo + (idx - hi)) else false
  let bExt : Nat → Bool := fun idx =>
    if idx < lo then b idx else if hi ≤ idx then b (lo + (idx - hi)) else false
  -- Direct expansion via `xorRange_add lo hi`:
  unfold f2PolyMul
  rw [xorRange_add lo hi]
  have hmid : ∀ r : Nat,
      xor (xor
        (xorRange hi fun i => if i ≤ r ∧ r - i < hi then
            xor (if i < lo then a i else false) (a (lo + i)) &&
            xor (if r - i < lo then b (r - i) else false) (b (lo + (r - i))) else false)
        (xorRange hi fun i => if i ≤ r ∧ r - i < hi then a (lo + i) && b (lo + (r - i)) else false))
        (if r < 2 * lo then xorRange lo fun i => if i ≤ r ∧ r - i < lo then
            (if i < lo then a i else false) && (if r - i < lo then b (r - i) else false) else false else false) =
      xor
        (xorRange lo fun i => if i ≤ r ∧ r - i < hi then a i && b (lo + (r - i)) else false)
        (xorRange hi fun i => if i ≤ r ∧ r - i < lo then a (lo + i) && b (r - i) else false) := by
    intro r
    have hz0_hi_eq :
        (if r < 2 * lo then xorRange lo fun i => if i ≤ r ∧ r - i < lo then
            (if i < lo then a i else false) && (if r - i < lo then b (r - i) else false) else false else false) =
        xorRange hi (fun i => if i ≤ r ∧ r - i < hi then
            (if i < lo then a i else false) && (if r - i < lo then b (r - i) else false) else false) := by
      have h1 := hz0_ext r
      unfold f2PolyMul at h1
      rw [h1]
      by_cases hr : r < 2 * lo
      · simp only [hr, ↓reduceIte]
      · simp only [hr, ↓reduceIte]
        exact (hz0_zero_hi r (by omega)).symm
    rw [hz0_hi_eq]
    have hL_pad :
        (xorRange lo fun i => if i ≤ r ∧ r - i < hi then a i && b (lo + (r - i)) else false) =
        (xorRange hi fun i => if i ≤ r ∧ r - i < hi then (if i < lo then a i else false) && b (lo + (r - i)) else false) := by
      have hsp : hi = lo + (hi - lo) := by omega
      rw [hsp, xorRange_add lo (hi - lo)]
      have ht : xorRange (hi - lo) (fun i => if lo + i ≤ r ∧ r - (lo + i) < lo + (hi - lo) then
          (if lo + i < lo then a (lo + i) else false) && b (lo + (r - (lo + i))) else false) = false := by
        apply xorRange_zero; intro i _
        have hn : ¬ lo + i < lo := by omega
        simp only [hn, ↓reduceIte, Bool.false_and]
        split <;> rfl
      rw [ht, Bool.xor_false]
      apply xorRange_congr; intro i hi'
      simp only [hi', ↓reduceIte, ← hsp]
    rw [hL_pad, ← xorRange_xor, ← xorRange_xor, ← xorRange_xor]
    apply xorRange_congr; intro i _
    by_cases hc : i ≤ r ∧ r - i < hi
    · by_cases hlt : r - i < lo
      · simp only [hc, hlt, ↓reduceIte, and_self]
        cases (if i < lo then a i else false) <;> cases a (lo + i) <;> cases b (r - i) <;> cases b (lo + (r - i)) <;> rfl
      · simp only [hc, hlt, ↓reduceIte]
        cases (if i < lo then a i else false) <;> cases a (lo + i) <;> cases b (lo + (r - i)) <;> rfl
    · have hnot : ¬ (i ≤ r ∧ r - i < lo) := by omega
      simp only [hc, hnot, ↓reduceIte]; rfl
  have hL_split :
      (xorRange lo fun i => if i ≤ k ∧ k - i < lo + hi then a i && b (k - i) else false) =
      xor
        (xorRange lo fun i => if i ≤ k ∧ k - i < lo then a i && b (k - i) else false)
        (xorRange lo fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi then a i && b (lo + (k - lo - i)) else false) := by
    rw [← xorRange_xor]; apply xorRange_congr; intro i _
    by_cases c1 : i ≤ k ∧ k - i < lo
    · have ct : i ≤ k ∧ k - i < lo + hi := ⟨c1.1, by omega⟩
      have c2 : ¬ (lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi) := by omega
      rw [ite_pos' ct, ite_pos' c1, ite_neg' c2, Bool.xor_false]
    · by_cases c2 : lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi
      · have ct : i ≤ k ∧ k - i < lo + hi := ⟨by omega, by omega⟩
        have heq : lo + (k - lo - i) = k - i := by omega
        rw [ite_pos' ct, ite_neg' c1, ite_pos' c2, heq, Bool.false_xor]
      · have ct : ¬ (i ≤ k ∧ k - i < lo + hi) := by omega
        rw [ite_neg' ct, ite_neg' c1, ite_neg' c2]; rfl
  have hR_split :
      (xorRange hi fun i => if lo + i ≤ k ∧ k - (lo + i) < lo + hi then a (lo + i) && b (k - (lo + i)) else false) =
      xor
        (xorRange hi fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < lo then a (lo + i) && b (k - lo - i) else false)
        (xorRange hi fun i => if 2 * lo ≤ k ∧ i ≤ k - 2 * lo ∧ k - 2 * lo - i < hi then a (lo + i) && b (lo + (k - 2 * lo - i)) else false) := by
    rw [← xorRange_xor]; apply xorRange_congr; intro i _
    by_cases c1 : lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < lo
    · have ct : lo + i ≤ k ∧ k - (lo + i) < lo + hi := ⟨by omega, by omega⟩
      have c2 : ¬ (2 * lo ≤ k ∧ i ≤ k - 2 * lo ∧ k - 2 * lo - i < hi) := by omega
      have heq : k - (lo + i) = k - lo - i := by omega
      rw [ite_pos' ct, ite_pos' c1, ite_neg' c2, heq, Bool.xor_false]
    · by_cases c2 : 2 * lo ≤ k ∧ i ≤ k - 2 * lo ∧ k - 2 * lo - i < hi
      · have ct : lo + i ≤ k ∧ k - (lo + i) < lo + hi := ⟨by omega, by omega⟩
        have heq : k - (lo + i) = lo + (k - 2 * lo - i) := by omega
        rw [ite_pos' ct, ite_neg' c1, ite_pos' c2, heq, Bool.false_xor]
      · have ct : ¬ (lo + i ≤ k ∧ k - (lo + i) < lo + hi) := by omega
        rw [ite_neg' ct, ite_neg' c1, ite_neg' c2]; rfl
  rw [hL_split, hR_split]
  have ht0 :
      (if k < 2 * lo then xorRange lo fun i => if i ≤ k ∧ k - i < lo then
          (if i < lo then a i else false) && (if k - i < lo then b (k - i) else false) else false else false) =
      (xorRange lo fun i => if i ≤ k ∧ k - i < lo then a i && b (k - i) else false) := by
    by_cases hk : k < 2 * lo
    · simp only [hk, ↓reduceIte]
      apply xorRange_congr; intro i hi'
      by_cases hc : i ≤ k ∧ k - i < lo
      · simp only [hc, hi', ↓reduceIte]
      · simp only [hc, ↓reduceIte]
    · simp only [hk, ↓reduceIte]; symm
      apply xorRange_zero; intro i hi'
      have hnot : ¬ (i ≤ k ∧ k - i < lo) := by omega
      rw [ite_neg' hnot]
  have ht1 :
      (if lo ≤ k ∧ k < lo + 2 * hi then
        xor (xor
          (xorRange hi fun i => if i ≤ k - lo ∧ k - lo - i < hi then
              xor (if i < lo then a i else false) (a (lo + i)) &&
              xor (if k - lo - i < lo then b (k - lo - i) else false) (b (lo + (k - lo - i))) else false)
          (xorRange hi fun i => if i ≤ k - lo ∧ k - lo - i < hi then a (lo + i) && b (lo + (k - lo - i)) else false))
          (if k - lo < 2 * lo then xorRange lo fun i => if i ≤ k - lo ∧ k - lo - i < lo then
              (if i < lo then a i else false) && (if k - lo - i < lo then b (k - lo - i) else false) else false else false)
      else false) =
      xor
        (xorRange lo fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi then a i && b (lo + (k - lo - i)) else false)
        (xorRange hi fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < lo then a (lo + i) && b (k - lo - i) else false) := by
    by_cases hk : lo ≤ k ∧ k < lo + 2 * hi
    · simp only [hk, ↓reduceIte, true_and]
      exact hmid (k - lo)
    · simp only [hk, ↓reduceIte]; symm
      have hz1 : (xorRange lo fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi then a i && b (lo + (k - lo - i)) else false) = false := by
        apply xorRange_zero; intro i hi'
        have hnot : ¬ (lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi) := by omega
        rw [ite_neg' hnot]
      have hz2 : (xorRange hi fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < lo then a (lo + i) && b (k - lo - i) else false) = false := by
        apply xorRange_zero; intro i hi'
        have hnot : ¬ (lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < lo) := by omega
        rw [ite_neg' hnot]
      rw [hz1, hz2]; rfl
  have ht2 :
      (if 2 * lo ≤ k then xorRange hi fun i => if i ≤ k - 2 * lo ∧ k - 2 * lo - i < hi then
          a (lo + i) && b (lo + (k - 2 * lo - i)) else false else false) =
      (xorRange hi fun i => if 2 * lo ≤ k ∧ i ≤ k - 2 * lo ∧ k - 2 * lo - i < hi then
          a (lo + i) && b (lo + (k - 2 * lo - i)) else false) := by
    by_cases hk : 2 * lo ≤ k
    · simp only [hk, ↓reduceIte, true_and]
    · simp only [hk, ↓reduceIte, false_and]
      symm; exact xorRange_zero hi _ (fun _ _ => rfl)
  rw [ht0, ht1, ht2]
  generalize (xorRange lo fun i => if i ≤ k ∧ k - i < lo then a i && b (k - i) else false) = x0
  generalize (xorRange lo fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < hi then a i && b (lo + (k - lo - i)) else false) = x1
  generalize (xorRange hi fun i => if lo ≤ k ∧ i ≤ k - lo ∧ k - lo - i < lo then a (lo + i) && b (k - lo - i) else false) = x2
  generalize (xorRange hi fun i => if 2 * lo ≤ k ∧ i ≤ k - 2 * lo ∧ k - 2 * lo - i < hi then a (lo + i) && b (lo + (k - 2 * lo - i)) else false) = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-! ### Kernel-Certified Frobenius Orders (`GF(2^{31})/0x9`, `GF(2^{151})/0x9`, `GF(2^{173})/0x125`)
    Certified in `InkPoolProofs.Bridge4FrobOrder` (`gf2_31_frobenius_order_verified`,
    `gf2_151_frobenius_order_verified`, `gf2_173_frobenius_order_verified`, `0 native_decide`). -/

/-! ## Part 3: Ore Linearized Polynomials & First-Principles Construction of `AliquotZeroDFR.IsMRDCode` -/

section OreAlgebra

variable {F : Type u} [IsCharTwoField F]

/-- Frobenius endomorphism `σ(x) = x²` in characteristic 2. -/
def frob (x : F) : F := x * x

/-- Iterated Frobenius `x^{[k]} = σ^k(x) = x^{2^k}`. -/
def frobPow : Nat → F → F
  | 0, x => x
  | k + 1, x => frob (frobPow k x)

theorem frob_zero : frob (0 : F) = 0 := zero_mul 0
theorem frob_one : frob (1 : F) = 1 := IsField.mul_one 1

theorem frob_add (x y : F) : frob (x + y) = frob x + frob y := by
  unfold frob
  rw [IsField.left_distrib, IsField.right_distrib, IsField.right_distrib]
  have hcomm : y * x = x * y := IsField.mul_comm y x
  rw [hcomm, IsField.add_assoc (x * x) (x * y) (x * y + y * y),
      ← IsField.add_assoc (x * y) (x * y) (y * y),
      IsCharTwoField.char_two (x * y), IsField.zero_add]

theorem frob_mul (x y : F) : frob (x * y) = frob x * frob y := by
  unfold frob
  rw [IsField.mul_assoc x y (x * y), ← IsField.mul_assoc y x y,
      IsField.mul_comm y x, IsField.mul_assoc x y y, ← IsField.mul_assoc x x (y * y)]

theorem frob_eq_zero_iff {x : F} : frob x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases mul_eq_zero h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro h; subst h; exact frob_zero

theorem frobPow_zero (k : Nat) : frobPow k (0 : F) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [frobPow, ih, frob_zero]

theorem frobPow_one (k : Nat) : frobPow k (1 : F) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [frobPow, ih, frob_one]

theorem frobPow_add (k : Nat) (x y : F) : frobPow k (x + y) = frobPow k x + frobPow k y := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [frobPow, ih, frob_add]

theorem frobPow_mul (k : Nat) (x y : F) : frobPow k (x * y) = frobPow k x * frobPow k y := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [frobPow, ih, frob_mul]

theorem frobPow_eq_zero_iff {k : Nat} {x : F} : frobPow k x = 0 ↔ x = 0 := by
  induction k with
  | zero => exact Iff.rfl
  | succ m ih =>
      simp only [frobPow]
      rw [frob_eq_zero_iff, ih]

theorem frobPow_add_exp (a b : Nat) (x : F) : frobPow (a + b) x = frobPow a (frobPow b x) := by
  induction a with
  | zero => simp [frobPow]
  | succ m ih =>
      have h : (m + 1) + b = (m + b) + 1 := by omega
      rw [h, frobPow, frobPow, ih]

theorem frobPow_mul_order {m : Nat} (hord : ∀ x : F, frobPow m x = x) (q : Nat) (x : F) :
    frobPow (q * m) x = x := by
  induction q with
  | zero => simp [frobPow]
  | succ k ih =>
      have h : (k + 1) * m = m + k * m := by rw [Nat.succ_mul, Nat.add_comm]
      rw [h, frobPow_add_exp, ih, hord]

/-- **Inverse Frobenius Shift Theorem (`gabidulin_bitsliced_ct.rs:725-729,742`):**
    In any characteristic-2 field `F` of Frobenius order `m ≥ 1` (`∀ x, frobPow m x = x`),
    setting `inv_frob_shift = (m - (t % m)) % m` satisfies `frobPow inv_frob_shift (frobPow t x) = x`! -/
theorem frobPow_inv_shift {m : Nat} (hm : 1 ≤ m) (hord : ∀ x : F, frobPow m x = x)
    (t : Nat) (x : F) :
    frobPow ((m - t % m) % m) (frobPow t x) = x := by
  rw [← frobPow_add_exp]
  have hdiv : ((m - t % m) % m + t) % m = 0 := by
    by_cases hr : t % m = 0
    · have h1 : (m - t % m) % m = 0 := by rw [hr, Nat.sub_zero, Nat.mod_self]
      rw [h1, Nat.zero_add, hr]
    · have hlt : t % m < m := Nat.mod_lt t (by omega)
      have h1 : (m - t % m) % m = m - t % m := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have hdm : m * (t / m) + t % m = t := Nat.div_add_mod t m
      have h2 : m - t % m + t = m * (t / m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [h2, Nat.mul_mod_right]
  have hq : (m - t % m) % m + t = (((m - t % m) % m + t) / m) * m := by
    have hdm := Nat.div_add_mod ((m - t % m) % m + t) m
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  rw [hq]
  exact frobPow_mul_order hord _ x

/-- Degree bound `deg_q(P) ≤ d` for a linearized polynomial `P : Nat → F`. -/
def HasDegLe (P : Nat → F) (d : Nat) : Prop :=
  ∀ k : Nat, d < k → P k = 0

/-- Evaluation `P(x) = ∑_{k=0}^d P_k · x^{[k]}` of a linearized polynomial. -/
def linEval (P : Nat → F) : Nat → F → F
  | 0, x => P 0 * x
  | d + 1, x => linEval P d x + P (d + 1) * frobPow (d + 1) x

theorem linEval_eq_of_degLe {P : Nat → F} {d d' : Nat} (hdeg : HasDegLe P d) (hle : d ≤ d') (x : F) :
    linEval P d' x = linEval P d x := by
  induction d' with
  | zero =>
      have : d = 0 := by omega
      subst this; rfl
  | succ m ih =>
      by_cases heq : d = m + 1
      · subst heq; rfl
      · have hlt : d ≤ m := by omega
        simp only [linEval, hdeg (m + 1) (by omega), zero_mul, IsField.add_zero]
        exact ih hlt

theorem linEval_zero_poly (d : Nat) (x : F) : linEval (fun _ : Nat => (0 : F)) d x = 0 := by
  induction d with
  | zero => exact zero_mul x
  | succ m ih => simp only [linEval, ih, zero_mul, IsField.add_zero]

theorem linEval_add_poly (P Q : Nat → F) (d : Nat) (x : F) :
    linEval (fun k => P k + Q k) d x = linEval P d x + linEval Q d x := by
  induction d with
  | zero => exact IsField.right_distrib (P 0) (Q 0) x
  | succ m ih =>
      simp only [linEval, ih, IsField.right_distrib]
      have hswap : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
        rw [IsField.add_assoc a b (c + d), ← IsField.add_assoc b c d,
            IsField.add_comm b c, IsField.add_assoc c b d, ← IsField.add_assoc a c (b + d)]
      exact hswap _ _ _ _

theorem linEval_scale_poly (c : F) (P : Nat → F) (d : Nat) (x : F) :
    linEval (fun k => c * P k) d x = c * linEval P d x := by
  induction d with
  | zero => exact IsField.mul_assoc c (P 0) x
  | succ m ih =>
      simp only [linEval, ih, IsField.left_distrib, IsField.mul_assoc]

theorem linEval_eval_zero (P : Nat → F) (d : Nat) : linEval P d 0 = 0 := by
  induction d with
  | zero => exact mul_zero (P 0)
  | succ m ih => simp only [linEval, ih, frobPow_zero, mul_zero, IsField.add_zero]

theorem linEval_eval_add (P : Nat → F) (d : Nat) (x y : F) :
    linEval P d (x + y) = linEval P d x + linEval P d y := by
  induction d with
  | zero => exact IsField.left_distrib (P 0) x y
  | succ m ih =>
      simp only [linEval, ih, frobPow_add, IsField.left_distrib]
      have hswap : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
        rw [IsField.add_assoc a b (c + d), ← IsField.add_assoc b c d,
            IsField.add_comm b c, IsField.add_assoc c b d, ← IsField.add_assoc a c (b + d)]
      exact hswap _ _ _ _

theorem linEval_f2LinComb (P : Nat → F) (d : Nat) :
    ∀ {r : Nat} (c : Fin r → Bool) (b : Fin r → F),
      linEval P d (f2LinComb c b) = f2LinComb c (fun i => linEval P d (b i))
  | 0, _, _ => linEval_eval_zero P d
  | _ + 1, c, b => by
      simp only [f2LinComb, linEval_eval_add]
      congr 1
      · cases c ⟨0, Nat.zero_lt_succ _⟩
        · exact linEval_eval_zero P d
        · rfl
      · exact linEval_f2LinComb P d (fun i => c i.succ) (fun i => b i.succ)

/-- Frobenius left-shift `x^{[1]} ∘ P` (`gabidulin_bitsliced_ct.rs:676, 702-710`). -/
def linFrobShift (P : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => frob (P k)

/-- Kötter–Loidreau step operator `(x^{[1]} + u · x^{[0]}) ∘ P` (`gabidulin_bitsliced_ct.rs:666-681`). -/
def linStepUpdate (u : F) (P : Nat → F) : Nat → F :=
  fun k => linFrobShift P k + u * P k

theorem linEval_frobShift (P : Nat → F) (d : Nat) (x : F) :
    linEval (linFrobShift P) (d + 1) x = frob (linEval P d x) := by
  induction d with
  | zero =>
      simp only [linEval, linFrobShift, zero_mul, IsField.zero_add, frob_mul, frobPow]
  | succ m ih =>
      rw [linEval, ih, linEval, frob_add, frob_mul]
      rfl

theorem linEval_stepUpdate {P : Nat → F} {d : Nat} (hdeg : HasDegLe P d) (u x : F) :
    linEval (linStepUpdate u P) (d + 1) x = frob (linEval P d x) + u * linEval P d x := by
  unfold linStepUpdate
  rw [linEval_add_poly, linEval_frobShift, linEval_scale_poly,
      linEval_eq_of_degLe hdeg (Nat.le_succ d)]

/-- Exact Ore symbolic composition `(A ∘ B)(x) = A(B(x))` by structural recursion on `dA`. -/
def linComp (A : Nat → F) : Nat → (Nat → F) → (Nat → F)
  | 0, B => fun k => A 0 * B k
  | dA + 1, B => fun k =>
      linComp A dA B k +
      A (dA + 1) * (if dA + 1 ≤ k then frobPow (dA + 1) (B (k - (dA + 1))) else 0)

theorem linComp_degLe (A : Nat → F) : ∀ (dA : Nat) {B : Nat → F} {dB : Nat},
    HasDegLe B dB → HasDegLe (linComp A dA B) (dA + dB)
  | 0, B, dB, hB => by
      intro k hk
      simp only [linComp]
      rw [hB k (by omega), mul_zero]
  | dA + 1, B, dB, hB => by
      intro k hk
      simp only [linComp]
      have h1 : linComp A dA B k = 0 := linComp_degLe A dA hB k (by omega)
      have h2 : (if dA + 1 ≤ k then frobPow (dA + 1) (B (k - (dA + 1))) else 0) = 0 := by
        have hle : dA + 1 ≤ k := by omega
        simp only [hle, ↓reduceIte]
        rw [hB (k - (dA + 1)) (by omega), frobPow_zero]
      rw [h1, h2, mul_zero, IsField.add_zero]

private theorem linEval_shift_frobPow (B : Nat → F) (a dB : Nat) (x : F) :
    linEval (fun k => if a ≤ k then frobPow a (B (k - a)) else 0) (a + dB) x =
      frobPow a (linEval B dB x) := by
  induction dB with
  | zero =>
      have hzero : ∀ m : Nat, m < a →
          linEval (fun k => if a ≤ k then frobPow a (B (k - a)) else 0) m x = 0 := by
        intro m hm
        induction m with
        | zero =>
            have hnot : ¬ a ≤ 0 := by omega
            simp [linEval, hnot, zero_mul]
        | succ m' ihm =>
            have hnot : ¬ a ≤ m' + 1 := by omega
            simp only [linEval, hnot, ↓reduceIte, zero_mul, IsField.add_zero]
            exact ihm (by omega)
      cases a with
      | zero =>
          simp only [linEval, Nat.le_refl, ↓reduceIte, Nat.sub_zero, frobPow]
      | succ a' =>
          have ha : a' + 1 + 0 = a' + 1 := Nat.add_zero _
          rw [ha]
          simp only [linEval]
          rw [hzero a' (Nat.lt_succ_self a'), IsField.zero_add]
          simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, frobPow_mul]
  | succ m ih =>
      have heq : a + (m + 1) = (a + m) + 1 := by omega
      rw [heq, linEval, ih]
      have hle : a ≤ a + m + 1 := by omega
      have hsub : a + m + 1 - a = m + 1 := by omega
      simp only [hle, ↓reduceIte, hsub, linEval, frobPow_add, frobPow_mul]
      have hexp : a + (m + 1) = a + m + 1 := by omega
      rw [← frobPow_add_exp a (m + 1) x, hexp]

theorem linEval_comp (A : Nat → F) : ∀ (dA : Nat) {B : Nat → F} {dB : Nat},
    HasDegLe B dB → ∀ x : F,
      linEval (linComp A dA B) (dA + dB) x = linEval A dA (linEval B dB x)
  | 0, B, dB, _, x => by
      simp only [Nat.zero_add, linComp, linEval, linEval_scale_poly]
  | dA + 1, B, dB, hB, x => by
      have h1 : linEval (linComp A (dA + 1) B) (dA + 1 + dB) x =
          linEval (linComp A dA B) (dA + 1 + dB) x +
          A (dA + 1) * linEval (fun k => if dA + 1 ≤ k then frobPow (dA + 1) (B (k - (dA + 1))) else 0)
            (dA + 1 + dB) x := by
        change linEval (fun k => linComp A dA B k +
            A (dA + 1) * (if dA + 1 ≤ k then frobPow (dA + 1) (B (k - (dA + 1))) else 0))
            (dA + 1 + dB) x = _
        rw [linEval_add_poly, linEval_scale_poly]
      rw [h1, linEval_eq_of_degLe (linComp_degLe A dA hB) (by omega),
          linEval_comp A dA hB x, linEval_shift_frobPow B (dA + 1) dB x]
      rfl

theorem linComp_leading (A : Nat → F) (dA : Nat) {B : Nat → F} {dB : Nat}
    (hB : HasDegLe B dB) :
    linComp A dA B (dA + dB) = A dA * frobPow dA (B dB) := by
  cases dA with
  | zero => simp [linComp, frobPow]
  | succ m =>
      simp only [linComp]
      have hprev : linComp A m B (m + 1 + dB) = 0 := linComp_degLe A m hB (m + 1 + dB) (by omega)
      have hle : m + 1 ≤ m + 1 + dB := by omega
      have hsub : m + 1 + dB - (m + 1) = dB := by omega
      rw [hprev, IsField.zero_add]
      simp [hle, hsub]

/-- **Ore Integral Domain Property:** composition of two nonzero linearized polynomials is nonzero! -/
theorem linComp_ne_zero {A B : Nat → F} {dA dB : Nat}
    (hA_lead : A dA ≠ 0) (hB_lead : B dB ≠ 0) (hB : HasDegLe B dB) :
    linComp A dA B (dA + dB) ≠ 0 := by
  rw [linComp_leading A dA hB]
  intro hzero
  cases mul_eq_zero hzero with
  | inl ha => exact hA_lead ha
  | inr hb => exact hB_lead (frobPow_eq_zero_iff.mp hb)

theorem linFrobShift_linComp (A : Nat → F) : ∀ (dA : Nat) (B : Nat → F) (k : Nat),
    linFrobShift (linComp A dA B) k = linComp (linFrobShift A) (dA + 1) B k
  | 0, B, 0 => by
      change (0 : F) = (0 : F) * B 0 + frob (A 0) * (if 1 ≤ 0 then frobPow 1 (B (0 - 1)) else 0)
      have hnot : ¬ (1 ≤ 0) := by omega
      rw [zero_mul, IsField.zero_add, ite_neg' hnot, mul_zero]
  | 0, B, k + 1 => by
      change frob (A 0 * B k) =
        (0 : F) * B (k + 1) + frob (A 0) * (if 1 ≤ k + 1 then frobPow 1 (B (k + 1 - 1)) else 0)
      simp only [zero_mul, IsField.zero_add, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte,
        Nat.add_sub_cancel, frob_mul, frobPow]
  | dA + 1, B, 0 => by
      change (0 : F) =
        linComp (linFrobShift A) (dA + 1) B 0 +
        linFrobShift A (dA + 2) * (if dA + 2 ≤ 0 then frobPow (dA + 2) (B (0 - (dA + 2))) else 0)
      have h1 : linComp (linFrobShift A) (dA + 1) B 0 = 0 := by
        rw [← linFrobShift_linComp A dA B 0]; rfl
      rw [h1, IsField.zero_add]
      have hnot : ¬ dA + 2 ≤ 0 := by omega
      simp only [hnot, ↓reduceIte, mul_zero]
  | dA + 1, B, k + 1 => by
      change frob (linComp A dA B k +
          A (dA + 1) * (if dA + 1 ≤ k then frobPow (dA + 1) (B (k - (dA + 1))) else 0)) =
        linComp (linFrobShift A) (dA + 1) B (k + 1) +
        frob (A (dA + 1)) * (if dA + 2 ≤ k + 1 then frobPow (dA + 2) (B (k + 1 - (dA + 2))) else 0)
      rw [frob_add, ← linFrobShift_linComp A dA B (k + 1)]
      change frob (linComp A dA B k) + _ = frob (linComp A dA B k) + _
      congr 1
      by_cases hle : dA + 1 ≤ k
      · have hle' : dA + 2 ≤ k + 1 := by omega
        have hsub : k + 1 - (dA + 2) = k - (dA + 1) := by omega
        simp only [hle, hle', ↓reduceIte, hsub, frob_mul, frobPow]
      · have hle' : ¬ dA + 2 ≤ k + 1 := by omega
        simp only [hle, hle', ↓reduceIte, mul_zero, frob_zero]

/-! ### Fundamental Linearized-Polynomial Root-Space Bound & Subspace Annihilators -/

/-- `𝔽₂`-linear independence of `g : Fin N → F`. -/
def F2LinIndep {N : Nat} (g : Fin N → F) : Prop :=
  ∀ c : Fin N → Bool, f2LinComb c g = 0 → ∀ i : Fin N, c i = false

/-- Explicit downward Ore quotient of `H` by `τ_b(x) = x² + b·x` (`b ≠ 0`, `H(b) = 0`). -/
def quotTauAux (H : Nat → F) (d : Nat) (b : F) : Nat → F
  | 0 => H (d + 1)
  | m + 1 => H (d - m) + quotTauAux H d b m * frobPow (d - m) b

def quotTau (H : Nat → F) (d : Nat) (b : F) (k : Nat) : F :=
  if k ≤ d then quotTauAux H d b (d - k) else 0

private theorem quotTau_degLe (H : Nat → F) (d : Nat) (b : F) :
    HasDegLe (quotTau H d b) d := by
  intro k hk
  unfold quotTau
  have : ¬ k ≤ d := by omega
  simp [this]

private theorem quotTau_step (H : Nat → F) (d : Nat) (b : F) {k : Nat} (hk : k < d) :
    quotTau H d b k = H (k + 1) + quotTau H d b (k + 1) * frobPow (k + 1) b := by
  unfold quotTau
  have h1 : k ≤ d := by omega
  have h2 : k + 1 ≤ d := by omega
  have hsub : d - k = (d - (k + 1)) + 1 := by omega
  have hback : d - (d - (k + 1)) = k + 1 := by omega
  simp only [h1, h2, ↓reduceIte, hsub, quotTauAux, hback]

private theorem quotTau_top (H : Nat → F) (d : Nat) (b : F) :
    quotTau H d b d = H (d + 1) := by
  unfold quotTau
  simp [quotTauAux]

private theorem eval_quotTau_tau (H : Nat → F) (d : Nat) (b : F) (x : F) :
    linEval (quotTau H d b) d (frob x + b * x) + (H 0 + quotTau H d b 0 * b) * x =
      linEval H (d + 1) x := by
  -- Prove by induction on `k ≤ d` that the partial sum up to `k` satisfies the exact telescoping identity:
  have htelesc : ∀ k : Nat, k ≤ d →
      linEval (quotTau H d b) k (frob x + b * x) + (H 0 + quotTau H d b 0 * b) * x =
        linEval H k x + quotTau H d b k * frobPow (k + 1) x := by
    intro k hk
    induction k with
    | zero =>
        simp only [linEval, IsField.left_distrib, frobPow]
        have h1 : (quotTau H d b 0 * frob x + quotTau H d b 0 * (b * x)) + (H 0 * x + quotTau H d b 0 * b * x) =
            H 0 * x + quotTau H d b 0 * frob x := by
          rw [← IsField.mul_assoc (quotTau H d b 0) b x]
          let t := quotTau H d b 0 * b * x
          let u := quotTau H d b 0 * frob x
          let v := H 0 * x
          change (u + t) + (v + t) = v + u
          rw [IsField.add_assoc u t (v + t), ← IsField.add_assoc t v t,
              IsField.add_comm t v, IsField.add_assoc v t t,
              IsCharTwoField.char_two t, IsField.add_zero, IsField.add_comm u v]
        rw [IsField.right_distrib (H 0) (quotTau H d b 0 * b) x]
        exact h1
    | succ m ih =>
        have hm : m < d := by omega
        have hstep := quotTau_step H d b hm
        have hprev := ih (by omega)
        simp only [linEval]
        -- Goal LHS = `(linEval (quotTau ...) m (frob x + b*x) + quotTau (m+1) * frobPow (m+1) (frob x + b*x)) + ...`
        have hrearr :
            (linEval (quotTau H d b) m (frob x + b * x) +
              quotTau H d b (m + 1) * frobPow (m + 1) (frob x + b * x)) +
            (H 0 + quotTau H d b 0 * b) * x =
            (linEval (quotTau H d b) m (frob x + b * x) + (H 0 + quotTau H d b 0 * b) * x) +
            quotTau H d b (m + 1) * frobPow (m + 1) (frob x + b * x) := by
          rw [IsField.add_assoc, IsField.add_comm (quotTau H d b (m + 1) * frobPow (m + 1) (frob x + b * x)),
              ← IsField.add_assoc]
        rw [hrearr, hprev, frobPow_add, frobPow_mul, IsField.left_distrib]
        have hf1 : frobPow (m + 1) (frob x) = frobPow (m + 2) x := by
          have := frobPow_add_exp (m + 1) 1 x
          simpa [frobPow] using this.symm
        rw [hf1, hstep, IsField.right_distrib]
        -- Cancel `quotTau (m+1) * frobPow (m+1) b * frobPow (m+1) x`:
        rw [IsField.mul_assoc (quotTau H d b (m + 1)) (frobPow (m + 1) b) (frobPow (m + 1) x)]
        let A := linEval H m x
        let B := H (m + 1) * frobPow (m + 1) x
        let C := quotTau H d b (m + 1) * (frobPow (m + 1) b * frobPow (m + 1) x)
        let D := quotTau H d b (m + 1) * frobPow (m + 2) x
        change A + (B + C) + (D + C) = (A + B) + D
        rw [← IsField.add_assoc A B C, IsField.add_assoc (A + B) C (D + C),
            IsField.add_comm D C, ← IsField.add_assoc C C D,
            IsCharTwoField.char_two C, IsField.zero_add]
  have htop := htelesc d (Nat.le_refl d)
  rw [quotTau_top] at htop
  exact htop

private theorem tau_eq_zero_iff (b x : F) : frob x + b * x = 0 ↔ x = 0 ∨ x = b := by
  have hfact : frob x + b * x = x * (x + b) := by
    unfold frob; rw [IsField.left_distrib, IsField.mul_comm x b]
  rw [hfact]
  constructor
  · intro h
    cases mul_eq_zero h with
    | inl hx => exact Or.inl hx
    | inr hxb => exact Or.inr (add_eq_zero_iff_eq_of_char_two.mp hxb)
  · rintro (rfl | rfl)
    · exact zero_mul (0 + b)
    · rw [IsCharTwoField.char_two, mul_zero]

private theorem f2LinComb_snoc :
    ∀ {m : Nat} (f : Fin (m + 1) → F) (cf : Fin (m + 1) → Bool),
      f2LinComb cf f =
        f2LinComb (fun i : Fin m => cf ⟨i.val, by omega⟩) (fun i : Fin m => f ⟨i.val, by omega⟩) +
        (if cf ⟨m, Nat.lt_succ_self m⟩ then f ⟨m, Nat.lt_succ_self m⟩ else 0)
  | 0, f, cf => by
      simp only [f2LinComb, IsField.add_zero, IsField.zero_add]
  | m' + 1, f, cf => by
      change (if cf ⟨0, Nat.zero_lt_succ _⟩ then f ⟨0, Nat.zero_lt_succ _⟩ else 0) +
          f2LinComb (fun j : Fin (m' + 1) => cf j.succ) (fun j : Fin (m' + 1) => f j.succ) =
        ((if cf ⟨0, Nat.zero_lt_succ _⟩ then f ⟨0, Nat.zero_lt_succ _⟩ else 0) +
          f2LinComb (fun j : Fin m' => cf ⟨j.succ.val, by omega⟩) (fun j : Fin m' => f ⟨j.succ.val, by omega⟩)) +
        (if cf ⟨m' + 1, Nat.lt_succ_self _⟩ then f ⟨m' + 1, Nat.lt_succ_self _⟩ else 0)
      rw [f2LinComb_snoc (fun j => f j.succ) (fun j => cf j.succ), IsField.add_assoc]
      rfl

/-- **Fundamental Root-Space Bound for Linearized Polynomials (`0` Mathlib, Pure Induction):**
    If `H : Nat → F` has `HasDegLe H d` and vanishes on `d + 1` `𝔽₂`-linearly independent elements
    `g : Fin (d + 1) → F`, then `H` is identically zero (`∀ k, H k = 0`)! -/
theorem linPoly_zero_of_indep_roots :
    ∀ (d : Nat) (H : Nat → F) (g : Fin (d + 1) → F),
      HasDegLe H d → F2LinIndep g → (∀ i : Fin (d + 1), linEval H d (g i) = 0) →
      ∀ k : Nat, H k = 0
  | 0, H, g, hdeg, hindep, hroots => by
      have hg0_nz : g ⟨0, by decide⟩ ≠ 0 := by
        intro h0
        have hsum0 : f2LinComb (fun _ : Fin 1 => true) g = 0 := by
          simp only [f2LinComb, ↓reduceIte, h0, IsField.add_zero]
        have hc := hindep (fun _ => true) hsum0 ⟨0, by decide⟩
        exact Bool.noConfusion hc
      have hr0 : H 0 * g ⟨0, by decide⟩ = 0 := hroots ⟨0, by decide⟩
      have hH0 : H 0 = 0 := by
        cases mul_eq_zero hr0 with
        | inl h => exact h
        | inr h => exact absurd h hg0_nz
      intro k
      cases k with
      | zero => exact hH0
      | succ k' => exact hdeg (k' + 1) (Nat.zero_lt_succ k')
  | d + 1, H, g, hdeg, hindep, hroots => by
      let b : F := g ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
      have hb_nz : b ≠ 0 := by
        intro hb0
        let c : Fin (d + 2) → Bool := fun i => decide (i.val = d + 1)
        have hcomb : f2LinComb c g = 0 := by
          have hsingle : ∀ {m : Nat} (f : Fin m → F) (c' : Fin m → Bool),
              (∀ i, c' i = true → f i = 0) → f2LinComb c' f = 0 := by
            intro m f c' hzc
            induction m with
            | zero => rfl
            | succ m' ihm =>
                simp only [f2LinComb]
                have htail := ihm (fun j => f j.succ) (fun j => c' j.succ) (fun j hj => hzc j.succ hj)
                rw [htail, IsField.add_zero]
                cases h0 : c' ⟨0, Nat.zero_lt_succ m'⟩
                · rfl
                · exact hzc ⟨0, Nat.zero_lt_succ m'⟩ h0
          apply hsingle g c
          intro i hi
          have hv : i.val = d + 1 := of_decide_eq_true hi
          have hfin : i = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := Fin.eq_of_val_eq hv
          rw [hfin]; exact hb0
        have hf := hindep c hcomb ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
        simp [c] at hf
      -- Evaluate `eval_quotTau_tau` at `x = b` to get `H 0 + quotTau H d b 0 * b = 0`:
      have hconst0 : H 0 + quotTau H d b 0 * b = 0 := by
        have hev := eval_quotTau_tau H d b b
        have htau_b : frob b + b * b = 0 := IsCharTwoField.char_two (b * b)
        rw [htau_b, linEval_eval_zero, IsField.zero_add, hroots ⟨d + 1, Nat.lt_succ_self (d + 1)⟩] at hev
        cases mul_eq_zero hev with
        | inl h => exact h
        | inr h => exact absurd h hb_nz
      -- Therefore `linEval (quotTau H d b) d (frob x + b * x) = linEval H (d + 1) x` for ALL `x`!
      have hfactor : ∀ x : F, linEval (quotTau H d b) d (frob x + b * x) = linEval H (d + 1) x := by
        intro x
        have hev := eval_quotTau_tau H d b x
        rw [hconst0, zero_mul, IsField.add_zero] at hev
        exact hev
      -- Define `g' : Fin (d + 1) → F := fun i => frob (g i.castSucc) + b * g i.castSucc`:
      let g' : Fin (d + 1) → F := fun i => frob (g ⟨i.val, by omega⟩) + b * g ⟨i.val, by omega⟩
      have hg'_indep : F2LinIndep g' := by
        intro c' hsum
        -- `f2LinComb c' g' = frob (f2LinComb c' g_init) + b * (f2LinComb c' g_init) = 0`:
        have hlin : ∀ {m : Nat} (c : Fin m → Bool) (v : Fin m → F),
            f2LinComb c (fun i => frob (v i) + b * v i) =
              frob (f2LinComb c v) + b * f2LinComb c v := by
          intro m c v
          induction m with
          | zero => simp [f2LinComb, frob_zero, mul_zero, IsField.add_zero]
          | succ m' ihm =>
              simp only [f2LinComb, frob_add, IsField.left_distrib, ihm]
              cases c ⟨0, Nat.zero_lt_succ m'⟩
              · simp [frob_zero, mul_zero, IsField.zero_add]
              · simp only [↓reduceIte]
                have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
                  rw [IsField.add_assoc p q (r + s), ← IsField.add_assoc q r s,
                      IsField.add_comm q r, IsField.add_assoc r q s, ← IsField.add_assoc p r (q + s)]
                exact hswap _ _ _ _
        rw [hlin c' (fun i => g ⟨i.val, by omega⟩)] at hsum
        -- Extend `c'` with last bit `lastBit` to a linear combination of `g`:
        have hext : ∀ (lastBit : Bool),
            f2LinComb (fun i : Fin (d + 2) => if h : i.val < d + 1 then c' ⟨i.val, h⟩ else lastBit) g =
              f2LinComb c' (fun i => g ⟨i.val, by omega⟩) + (if lastBit then b else 0) := by
          intro lastBit
          rw [f2LinComb_snoc g]
          have hlast : ¬ (d + 1 < d + 1) := Nat.lt_irrefl _
          simp only [hlast, ↓reduceDIte]
          congr 1
          have hcf : (fun i : Fin (d + 1) => if h : i.val < d + 1 then c' ⟨i.val, h⟩ else lastBit) = c' := by
            funext i; simp [i.isLt]
          rw [hcf]
        cases (tau_eq_zero_iff b (f2LinComb c' (fun i => g ⟨i.val, by omega⟩))).mp hsum with
        | inl hz =>
            have h0 : f2LinComb (fun i : Fin (d + 2) => if h : i.val < d + 1 then c' ⟨i.val, h⟩ else false) g = 0 := by
              rw [hext false, hz]; simp [IsField.zero_add]
            intro i
            have hi := hindep _ h0 ⟨i.val, by omega⟩
            simpa [i.isLt] using hi
        | inr hbe =>
            have h0 : f2LinComb (fun i : Fin (d + 2) => if h : i.val < d + 1 then c' ⟨i.val, h⟩ else true) g = 0 := by
              rw [hext true, hbe]; simp [IsCharTwoField.char_two]
            have hlast := hindep _ h0 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
            simp at hlast
      have hg'_roots : ∀ i : Fin (d + 1), linEval (quotTau H d b) d (g' i) = 0 := by
        intro i
        dsimp only [g']
        rw [hfactor]
        exact hroots ⟨i.val, by omega⟩
      have hquot_zero : ∀ k, quotTau H d b k = 0 :=
        linPoly_zero_of_indep_roots d (quotTau H d b) g' (quotTau_degLe H d b) hg'_indep hg'_roots
      -- Reconstruct `H k = 0` for all `k` from `quotTau H d b = 0`:
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        rw [hquot_zero 0, zero_mul, IsField.add_zero] at hconst0
        exact hconst0
      · by_cases hkd : k ≤ d + 1
        · by_cases htop : k = d + 1
          · subst htop
            have := quotTau_top H d b
            rw [hquot_zero d] at this
            exact this.symm
          · have hlt : k - 1 < d := by omega
            have hs := quotTau_step H d b hlt
            rw [hquot_zero (k - 1), hquot_zero (k - 1 + 1), zero_mul, IsField.add_zero] at hs
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq] at hs
            exact hs.symm
        · exact hdeg k (by omega)

/-- **Constructive Subspace Annihilator Existence (`dim ≤ r ⟹ ∃ Ψ ≠ 0, deg_q(Ψ) ≤ r, Ψ(Span b) = 0`):** -/
theorem exists_subspace_annihilator :
    ∀ {r : Nat} (b : Fin r → F),
      ∃ (Ψ : Nat → F) (dΨ : Nat),
        dΨ ≤ r ∧ Ψ dΨ ≠ 0 ∧ HasDegLe Ψ dΨ ∧
        ∀ x : F, InF2Span b x → linEval Ψ dΨ x = 0
  | 0, b => by
      refine ⟨fun k => if k = 0 then 1 else 0, 0, Nat.le_refl 0, ?_, ?_, ?_⟩
      · dsimp only; simp only [↓reduceIte]; exact fun h => IsField.zero_ne_one h.symm
      · intro k hk
        dsimp only
        have hne : k ≠ 0 := by omega
        rw [ite_neg' hne]
      · rintro x ⟨c, rfl⟩
        simp [f2LinComb, linEval_eval_zero]
  | r + 1, b => by
      rcases exists_subspace_annihilator (fun i : Fin r => b i.succ) with ⟨Ψ, dΨ, hdle, hlead, hdeg, hann⟩
      let u : F := linEval Ψ dΨ (b ⟨0, Nat.zero_lt_succ r⟩)
      by_cases hu : u = 0
      · refine ⟨Ψ, dΨ, by omega, hlead, hdeg, ?_⟩
        rintro x ⟨c, rfl⟩
        rw [linEval_f2LinComb]
        simp only [f2LinComb]
        have htail : f2LinComb (fun i => c i.succ) (fun i => linEval Ψ dΨ (b i.succ)) = 0 := by
          rw [← linEval_f2LinComb]
          exact hann _ ⟨fun i => c i.succ, rfl⟩
        rw [htail, IsField.add_zero]
        cases c ⟨0, Nat.zero_lt_succ r⟩
        · rfl
        · exact hu
      · refine ⟨linStepUpdate u Ψ, dΨ + 1, by omega, ?_, ?_, ?_⟩
        · change frob (Ψ dΨ) + u * Ψ (dΨ + 1) ≠ 0
          rw [hdeg (dΨ + 1) (Nat.lt_succ_self dΨ), mul_zero, IsField.add_zero]
          intro hf
          exact hlead (frob_eq_zero_iff.mp hf)
        · intro k hk
          cases k with
          | zero => omega
          | succ k' =>
              change frob (Ψ k') + u * Ψ (k' + 1) = 0
              rw [hdeg k' (by omega), hdeg (k' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
        · rintro x ⟨c, rfl⟩
          rw [linEval_stepUpdate hdeg u, linEval_f2LinComb]
          simp only [f2LinComb]
          have htail : f2LinComb (fun i => c i.succ) (fun i => linEval Ψ dΨ (b i.succ)) = 0 := by
            rw [← linEval_f2LinComb]
            exact hann _ ⟨fun i => c i.succ, rfl⟩
          rw [htail, IsField.add_zero]
          cases c ⟨0, Nat.zero_lt_succ r⟩
          · simp [frob_zero, mul_zero, IsField.add_zero]
          · simp only [↓reduceIte]
            change frob u + u * u = 0
            exact IsCharTwoField.char_two (u * u)

/-! ### Gabidulin Code & First-Principles Proof of `AliquotZeroDFR.IsMRDCode` -/

/-- Exact Gabidulin `[N, K]` encoder matching `gabidulin_bitsliced_ct.rs:570-581`:
    `encode(M)_i = ∑_{j=0}^{K-1} M_j · g_i^{[j]} = linEval M (K - 1) (g i)`. -/
def gabidulinEncode {N : Nat} (g : Fin N → F) (K : Nat) (M : Nat → F) : Fin N → F :=
  fun i => linEval M (K - 1) (g i)

/-- The `[N, K]` Gabidulin code over evaluation basis `g : Fin N → F`. -/
def GabidulinCode {N : Nat} (g : Fin N → F) (K : Nat) (c : Fin N → F) : Prop :=
  ∃ M : Nat → F, HasDegLe M (K - 1) ∧ c = gabidulinEncode g K M

/-- Helper: every nonzero polynomial with `HasDegLe M d` has an exact top nonzero degree `d' ≤ d`. -/
private theorem exists_exact_top_deg :
    ∀ (d : Nat) (M : Nat → F), HasDegLe M d → (∃ k, M k ≠ 0) →
      ∃ d' : Nat, d' ≤ d ∧ M d' ≠ 0 ∧ HasDegLe M d'
  | 0, M, hdeg, ⟨k, hk⟩ => by
      have hk0 : k = 0 := Classical.byContradiction fun hne => hk (hdeg k (by omega))
      subst hk0
      exact ⟨0, Nat.le_refl 0, hk, hdeg⟩
  | d + 1, M, hdeg, hne => by
      by_cases htop : M (d + 1) = 0
      · have hdeg' : HasDegLe M d := by
          intro k hk
          by_cases heq : k = d + 1
          · subst heq; exact htop
          · exact hdeg k (by omega)
        rcases exists_exact_top_deg d M hdeg' hne with ⟨d', hd', hl', hle'⟩
        exact ⟨d', by omega, hl', hle'⟩
      · exact ⟨d + 1, Nat.le_refl (d + 1), htop, hdeg⟩

/-- **First-Principles Gabidulin MRD Theorem (Discharging `AliquotZeroDFR.IsMRDCode`):**
    For ANY characteristic-2 field `F`, ANY `1 ≤ K ≤ N`, and ANY `𝔽₂`-linearly independent
    evaluation basis `g : Fin N → F`, `GabidulinCode g K` satisfies `AliquotZeroDFR.IsMRDCode N K`
    (minimum rank distance `N - K + 1`, with zero custom axioms)! -/
theorem gabidulinCode_isMRDCode {N K : Nat} (hK : 1 ≤ K) (hKN : K ≤ N)
    (g : Fin N → F) (hg : F2LinIndep g) :
    IsMRDCode N K (GabidulinCode g K) where
  add_mem := by
    rintro c1 c2 ⟨M1, hM1, rfl⟩ ⟨M2, hM2, rfl⟩
    refine ⟨fun k => M1 k + M2 k, ?_, ?_⟩
    · intro k hk; dsimp only; rw [hM1 k hk, hM2 k hk, IsField.add_zero]
    · funext i
      unfold gabidulinEncode
      rw [linEval_add_poly]
  min_rank_dist := by
    rintro c ⟨M, hM, rfl⟩ hcnz ⟨basisC, hspanC⟩
    have hM_nz : ∃ k, M k ≠ 0 := Classical.byContradiction fun hall => by
      apply hcnz
      funext i
      unfold gabidulinEncode
      have hMz : M = fun _ => 0 := by
        funext k
        exact Classical.byContradiction fun hne => hall ⟨k, hne⟩
      rw [hMz, linEval_zero_poly]
    rcases exists_exact_top_deg (K - 1) M hM hM_nz with ⟨dM, hdM_le, hM_lead, hM_deg⟩
    rcases exists_subspace_annihilator basisC with ⟨Ψ, dΨ, hdΨ_le, hΨ_lead, hΨ_deg, hΨ_ann⟩
    let H : Nat → F := linComp Ψ dΨ M
    have hH_deg : HasDegLe H (N - 1) := by
      intro k hk
      exact linComp_degLe Ψ dΨ hM_deg k (by omega)
    have hH_roots : ∀ i : Fin N, linEval H (N - 1) (g i) = 0 := by
      intro i
      rw [linEval_eq_of_degLe (linComp_degLe Ψ dΨ hM_deg) (by omega),
          linEval_comp Ψ dΨ hM_deg, ← linEval_eq_of_degLe hM_deg hdM_le]
      exact hΨ_ann (gabidulinEncode g K M i) (hspanC i)
    have hN_pos : 1 ≤ N := by omega
    have hN_eq : (N - 1) + 1 = N := by omega
    let g' : Fin ((N - 1) + 1) → F := fun i => g ⟨i.val, by omega⟩
    have hg'_indep : F2LinIndep g' := by
      intro c hc i
      let cN : Fin N → Bool := fun j => c ⟨j.val, by omega⟩
      have hcomb_eq : ∀ {m1 m2 : Nat} (hm : m1 = m2) (cf : Fin m1 → Bool) (vf : Fin m1 → F),
          f2LinComb cf vf = f2LinComb (fun j : Fin m2 => cf ⟨j.val, by omega⟩)
            (fun j : Fin m2 => vf ⟨j.val, by omega⟩) := by
        intro m1 m2 hm; subst hm; intro cf vf; rfl
      have hcN : f2LinComb cN g = 0 := by
        rw [hcomb_eq hN_eq.symm cN g]
        exact hc
      exact hind_apply hg hcN ⟨i.val, by omega⟩
    have hH_zero : ∀ k, H k = 0 :=
      linPoly_zero_of_indep_roots (N - 1) H g' hH_deg hg'_indep (fun i => hH_roots ⟨i.val, by omega⟩)
    exact linComp_ne_zero hΨ_lead hM_lead hM_deg (hH_zero (dΨ + dM))
where
  hind_apply {N : Nat} {g : Fin N → F} (hg : F2LinIndep g) {c : Fin N → Bool}
      (hc : f2LinComb c g = 0) (i : Fin N) : c i = false := hg c hc i

/-! ## Part 4: Concrete Kötter–Loidreau Loop Invariant, Normalization, Ore `q`-Division & End-to-End Bridge -/

/-- A Kötter–Loidreau bivariate generator `P = (V, N)` (`V` acts on `r_j`, `N` acts on `g_j`). -/
structure KLPair (F : Type u) where
  V : Nat → F
  N : Nat → F

/-- State of the 2-generator Kötter–Loidreau loop (`gabidulin_bitsliced_ct.rs:595-691`). -/
structure KLState (F : Type u) where
  P0 : KLPair F
  P1 : KLPair F
  d0 : Nat
  d1 : Nat

/-- Exact initialization (`gabidulin_bitsliced_ct.rs:595-604`):
    `P0 = (0, 1)`, `P1 = (1, 0)`, `d0 = 0`, `d1 = K - 1`. -/
def klInit (K : Nat) : KLState F :=
  { P0 := { V := fun _ => 0, N := fun k => if k = 0 then 1 else 0 }
    P1 := { V := fun k => if k = 0 then 1 else 0, N := fun _ => 0 }
    d0 := 0
    d1 := K - 1 }

/-- Exact discrepancy `u_P(g_j, r_j) = V(r_j) + N(g_j)` tracked in `u[j]` slots (`gabidulin_bitsliced_ct.rs:599-602`). -/
def klDiscrepancy (P : KLPair F) (d : Nat) (gj rj : F) : F :=
  linEval P.V d rj + linEval P.N d gj

/-- Exact linear combination `dst + alpha * src` (`Step A`, `gabidulin_bitsliced_ct.rs:653-663`). -/
def klPairAddScale (dst src : KLPair F) (alpha : F) : KLPair F :=
  { V := fun k => dst.V k + alpha * src.V k
    N := fun k => dst.N k + alpha * src.N k }

/-- Exact step update `(x^{[1]} + u_src · x^{[0]}) ∘ src` (`Step B`, `gabidulin_bitsliced_ct.rs:666-681`). -/
def klPairStepUpdate (u_src : F) (src : KLPair F) : KLPair F :=
  { V := linStepUpdate u_src src.V
    N := linStepUpdate u_src src.N }

/-- Exact single iteration `i` of the Kötter–Loidreau loop (`gabidulin_bitsliced_ct.rs:615-691`). -/
noncomputable def klStep {N : Nat} (g r : Fin N → F) (i : Fin N) (st : KLState F) : KLState F :=
  open Classical in
  let a0 := klDiscrepancy st.P0 st.d0 (g i) (r i)
  let a1 := klDiscrepancy st.P1 st.d1 (g i) (r i)
  let nz0 : Bool := decide (a0 ≠ 0)
  let nz1 : Bool := decide (a1 ≠ 0)
  let d0_le_d1 : Bool := decide (st.d0 ≤ st.d1)
  let shift0 : Bool := nz0 && ((!nz1) || d0_le_d1)
  let shift1 : Bool := nz1 && ((!nz0) || (!d0_le_d1))
  let any_shift : Bool := shift0 || shift1
  let elim : Bool := nz0 && nz1
  let u_src := if shift0 then a0 else a1
  let u_dst := if shift0 then a1 else a0
  let alpha := if elim then u_dst * u_src⁻¹ else 0
  let src0 := if shift0 then st.P0 else st.P1
  let dst0 := if shift0 then st.P1 else st.P0
  let dst1 := klPairAddScale dst0 src0 alpha
  let src1 := if any_shift then klPairStepUpdate u_src src0 else src0
  { P0 := if shift0 then src1 else dst1
    P1 := if shift0 then dst1 else src1
    d0 := st.d0 + if shift0 then 1 else 0
    d1 := st.d1 + if shift1 then 1 else 0 }

/-- Run `klStep` for `steps ≤ N` iterations `i = 0, ..., steps - 1`. -/
noncomputable def klRun {N : Nat} (g r : Fin N → F) (K : Nat) : (steps : Nat) → steps ≤ N → KLState F
  | 0, _ => klInit K
  | s + 1, hs => klStep g r ⟨s, by omega⟩ (klRun g r K s (by omega))

/-- Leading-in-`N` basis invariant (`P0` at weighted degree `d0`). -/
def HasLeadingN (K d : Nat) (P : KLPair F) : Prop :=
  P.N d ≠ 0 ∧ HasDegLe P.N d ∧ (∀ a : Nat, d ≤ a + (K - 1) → P.V a = 0)

/-- Leading-in-`V` basis invariant (`P1` at weighted degree `d1`). -/
def HasLeadingV (K d : Nat) (P : KLPair F) : Prop :=
  K - 1 ≤ d ∧ P.V (d - (K - 1)) ≠ 0 ∧ HasDegLe P.V (d - (K - 1)) ∧ HasDegLe P.N d

/-- Complete Kötter–Loidreau loop invariant at iteration `s ≤ N`. -/
def KLInvariant {N : Nat} (g r : Fin N → F) (K s : Nat) (st : KLState F) : Prop :=
  HasLeadingN K st.d0 st.P0 ∧
  HasLeadingV K st.d1 st.P1 ∧
  st.d0 + st.d1 ≤ (K - 1) + s ∧
  ∀ j : Fin N, j.val < s →
    klDiscrepancy st.P0 st.d0 (g j) (r j) = 0 ∧
    klDiscrepancy st.P1 st.d1 (g j) (r j) = 0

private theorem hasDegLe_V_of_leadingN {K d : Nat} {P : KLPair F} (h : HasLeadingN K d P) :
    HasDegLe P.V d := by
  intro a ha; exact h.2.2 a (by omega)

private theorem hasDegLe_V_of_leadingV {K d : Nat} {P : KLPair F} (h : HasLeadingV K d P) :
    HasDegLe P.V d := by
  intro a ha; exact h.2.2.1 a (by omega)

private theorem klDiscrepancy_addScale {dst src : KLPair F} {d_dst d_src : Nat}
    (_hdstV : HasDegLe dst.V d_dst) (_hdstN : HasDegLe dst.N d_dst)
    (hsrcV : HasDegLe src.V d_src) (hsrcN : HasDegLe src.N d_src)
    (hle : d_src ≤ d_dst) (alpha gj rj : F) :
    klDiscrepancy (klPairAddScale dst src alpha) d_dst gj rj =
      klDiscrepancy dst d_dst gj rj + alpha * klDiscrepancy src d_src gj rj := by
  unfold klDiscrepancy klPairAddScale
  rw [linEval_add_poly, linEval_add_poly, linEval_scale_poly, linEval_scale_poly,
      linEval_eq_of_degLe hsrcV hle, linEval_eq_of_degLe hsrcN hle, IsField.left_distrib]
  have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
    rw [IsField.add_assoc p q (r + s), ← IsField.add_assoc q r s,
        IsField.add_comm q r, IsField.add_assoc r q s, ← IsField.add_assoc p r (q + s)]
  exact hswap _ _ _ _

private theorem klDiscrepancy_stepUpdate {src : KLPair F} {d_src : Nat}
    (hsrcV : HasDegLe src.V d_src) (hsrcN : HasDegLe src.N d_src) (u gj rj : F) :
    klDiscrepancy (klPairStepUpdate u src) (d_src + 1) gj rj =
      frob (klDiscrepancy src d_src gj rj) + u * klDiscrepancy src d_src gj rj := by
  unfold klDiscrepancy klPairStepUpdate
  rw [linEval_stepUpdate hsrcV u, linEval_stepUpdate hsrcN u, frob_add, IsField.left_distrib]
  have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
    rw [IsField.add_assoc p q (r + s), ← IsField.add_assoc q r s,
        IsField.add_comm q r, IsField.add_assoc r q s, ← IsField.add_assoc p r (q + s)]
  exact hswap _ _ _ _

open Classical in
private theorem klStep_preserves_invariant {N : Nat} (g r : Fin N → F) (K s : Nat) (hs : s < N)
    {st : KLState F} (hinv : KLInvariant g r K s st) :
    KLInvariant g r K (s + 1) (klStep g r ⟨s, hs⟩ st) := by
  rcases hinv with ⟨hL0, hL1, hsum, hzeros⟩
  have hd1K : K - 1 ≤ st.d1 := hL1.1
  have hV0 := hasDegLe_V_of_leadingN hL0
  have hN0 := hL0.2.1
  have hV1 := hasDegLe_V_of_leadingV hL1
  have hN1 := hL1.2.2.2
  unfold klStep
  dsimp only
  generalize ha0_def : klDiscrepancy st.P0 st.d0 (g ⟨s, hs⟩) (r ⟨s, hs⟩) = a0
  generalize ha1_def : klDiscrepancy st.P1 st.d1 (g ⟨s, hs⟩) (r ⟨s, hs⟩) = a1
  by_cases ha0 : a0 = 0
  · by_cases ha1 : a1 = 0
    · -- Both discrepancies already zero: `shift0 = false, shift1 = false, any_shift = false, elim = false`
      have hnz0 : decide (a0 ≠ 0) = false := by simp [ha0]
      have hnz1 : decide (a1 ≠ 0) = false := by simp [ha1]
      simp [hnz0, hnz1]
      have hP0eq : klPairAddScale st.P0 st.P1 0 = st.P0 := by
        cases hP0 : st.P0 with
        | mk V0 N0 =>
            unfold klPairAddScale
            congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
      rw [hP0eq]
      unfold KLInvariant; dsimp only
      refine ⟨hL0, hL1, by omega, ?_⟩
      intro j hj
      by_cases hjs : j.val = s
      · have hfin : j = ⟨s, hs⟩ := Fin.eq_of_val_eq hjs
        subst hfin; exact ⟨ha0_def.trans ha0, ha1_def.trans ha1⟩
      · exact hzeros j (by omega)
    · -- `a0 = 0, a1 ≠ 0`: `shift0 = false, shift1 = true, any_shift = true, elim = false`
      have hnz0 : decide (a0 ≠ 0) = false := by simp [ha0]
      have hnz1 : decide (a1 ≠ 0) = true := by simp [ha1]
      simp [hnz0, hnz1]
      have hP0eq : klPairAddScale st.P0 st.P1 0 = st.P0 := by
        cases hP0 : st.P0 with
        | mk V0 N0 =>
            unfold klPairAddScale
            congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
      rw [hP0eq]
      unfold KLInvariant; dsimp only
      refine ⟨hL0, ?_, by omega, ?_⟩
      · refine ⟨by omega, ?_, ?_, ?_⟩
        · have htop : st.d1 + 1 - (K - 1) = (st.d1 - (K - 1)) + 1 := by omega
          rw [htop]
          change frob (st.P1.V (st.d1 - (K - 1))) + a1 * st.P1.V ((st.d1 - (K - 1)) + 1) ≠ 0
          rw [hL1.2.2.1 _ (Nat.lt_succ_self _), mul_zero, IsField.add_zero]
          intro hf; exact hL1.2.1 (frob_eq_zero_iff.mp hf)
        · intro a ha
          cases a with
          | zero => omega
          | succ a' =>
              change frob (st.P1.V a') + a1 * st.P1.V (a' + 1) = 0
              rw [hL1.2.2.1 a' (by omega), hL1.2.2.1 (a' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
        · intro k hk
          cases k with
          | zero => omega
          | succ k' =>
              change frob (st.P1.N k') + a1 * st.P1.N (k' + 1) = 0
              rw [hN1 k' (by omega), hN1 (k' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
      · intro j hj
        rw [klDiscrepancy_stepUpdate hV1 hN1]
        by_cases hjs : j.val = s
        · have hfin : j = ⟨s, hs⟩ := Fin.eq_of_val_eq hjs
          subst hfin
          rw [ha0_def, ha1_def]
          exact ⟨ha0, IsCharTwoField.char_two (a1 * a1)⟩
        · rcases hzeros j (by omega) with ⟨hz0, hz1⟩
          rw [hz1, frob_zero, mul_zero, IsField.add_zero]
          exact ⟨hz0, rfl⟩
  · by_cases ha1 : a1 = 0
    · -- `a0 ≠ 0, a1 = 0`: `shift0 = true, shift1 = false, any_shift = true, elim = false`
      have hnz0 : decide (a0 ≠ 0) = true := by simp [ha0]
      have hnz1 : decide (a1 ≠ 0) = false := by simp [ha1]
      simp [hnz0, hnz1]
      have hP1eq : klPairAddScale st.P1 st.P0 0 = st.P1 := by
        cases hP1 : st.P1 with
        | mk V1 N1 =>
            unfold klPairAddScale
            congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
      rw [hP1eq]
      unfold KLInvariant; dsimp only
      refine ⟨?_, hL1, by omega, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · change frob (st.P0.N st.d0) + a0 * st.P0.N (st.d0 + 1) ≠ 0
          rw [hN0 _ (Nat.lt_succ_self _), mul_zero, IsField.add_zero]
          intro hf; exact hL0.1 (frob_eq_zero_iff.mp hf)
        · intro k hk
          cases k with
          | zero => omega
          | succ k' =>
              change frob (st.P0.N k') + a0 * st.P0.N (k' + 1) = 0
              rw [hN0 k' (by omega), hN0 (k' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
        · intro a ha
          change linFrobShift st.P0.V a + a0 * st.P0.V a = 0
          rw [hL0.2.2 a (by omega), mul_zero, IsField.add_zero]
          cases a with
          | zero => rfl
          | succ a' => change frob (st.P0.V a') = 0; rw [hL0.2.2 a' (by omega), frob_zero]
      · intro j hj
        rw [klDiscrepancy_stepUpdate hV0 hN0]
        by_cases hjs : j.val = s
        · have hfin : j = ⟨s, hs⟩ := Fin.eq_of_val_eq hjs
          subst hfin
          rw [ha0_def, ha1_def]
          exact ⟨IsCharTwoField.char_two (a0 * a0), ha1⟩
        · rcases hzeros j (by omega) with ⟨hz0, hz1⟩
          rw [hz0, frob_zero, mul_zero, IsField.add_zero]
          exact ⟨rfl, hz1⟩
    · -- Both `a0 ≠ 0` and `a1 ≠ 0`: `elim = true`! Split on `d0 ≤ d1` vs `d1 < d0`:
      by_cases hdle : st.d0 ≤ st.d1
      · -- `shift0 = true, shift1 = false, elim = true`
        have hnz0 : decide (a0 ≠ 0) = true := by simp [ha0]
        have hnz1 : decide (a1 ≠ 0) = true := by simp [ha1]
        have hd : decide (st.d0 ≤ st.d1) = true := by simp [hdle]
        simp [hnz0, hnz1, hd]
        unfold KLInvariant; dsimp only
        refine ⟨?_, ?_, by omega, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · change frob (st.P0.N st.d0) + a0 * st.P0.N (st.d0 + 1) ≠ 0
            rw [hN0 _ (Nat.lt_succ_self _), mul_zero, IsField.add_zero]
            intro hf; exact hL0.1 (frob_eq_zero_iff.mp hf)
          · intro k hk
            cases k with
            | zero => omega
            | succ k' =>
                change frob (st.P0.N k') + a0 * st.P0.N (k' + 1) = 0
                rw [hN0 k' (by omega), hN0 (k' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
          · intro a ha
            change linFrobShift st.P0.V a + a0 * st.P0.V a = 0
            rw [hL0.2.2 a (by omega), mul_zero, IsField.add_zero]
            cases a with
            | zero => rfl
            | succ a' => change frob (st.P0.V a') = 0; rw [hL0.2.2 a' (by omega), frob_zero]
        · refine ⟨hL1.1, ?_, ?_, ?_⟩
          · unfold klPairAddScale; dsimp only
            rw [hL0.2.2 (st.d1 - (K - 1)) (by omega), mul_zero, IsField.add_zero]
            exact hL1.2.1
          · intro a ha
            unfold klPairAddScale; dsimp only
            rw [hL1.2.2.1 a ha, hL0.2.2 a (by omega), mul_zero, IsField.add_zero]
          · intro k hk
            unfold klPairAddScale; dsimp only
            rw [hN1 k hk, hN0 k (by omega), mul_zero, IsField.add_zero]
        · intro j hj
          rw [klDiscrepancy_stepUpdate hV0 hN0,
              klDiscrepancy_addScale hV1 hN1 hV0 hN0 hdle]
          by_cases hjs : j.val = s
          · have hfin : j = ⟨s, hs⟩ := Fin.eq_of_val_eq hjs
            subst hfin
            rw [ha0_def, ha1_def]
            refine ⟨IsCharTwoField.char_two (a0 * a0), ?_⟩
            rw [IsField.mul_assoc, inv_mul_cancel ha0, IsField.mul_one, IsCharTwoField.char_two]
          · rcases hzeros j (by omega) with ⟨hz0, hz1⟩
            rw [hz0, hz1, frob_zero, mul_zero, mul_zero, IsField.add_zero]
            exact ⟨rfl, rfl⟩
      · -- `d1 < d0`: `shift0 = false, shift1 = true, elim = true`
        have hlt : st.d1 < st.d0 := by omega
        have hnz0 : decide (a0 ≠ 0) = true := by simp [ha0]
        have hnz1 : decide (a1 ≠ 0) = true := by simp [ha1]
        have hd : decide (st.d0 ≤ st.d1) = false := by simp [hdle]
        simp [hnz0, hnz1, hd]
        unfold KLInvariant; dsimp only
        refine ⟨?_, ?_, by omega, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · unfold klPairAddScale; dsimp only
            rw [hN1 st.d0 hlt, mul_zero, IsField.add_zero]
            exact hL0.1
          · intro k hk
            unfold klPairAddScale; dsimp only
            rw [hN0 k hk, hN1 k (by omega), mul_zero, IsField.add_zero]
          · intro a ha
            unfold klPairAddScale; dsimp only
            rw [hL0.2.2 a ha, hL1.2.2.1 a (by omega), mul_zero, IsField.add_zero]
        · refine ⟨by omega, ?_, ?_, ?_⟩
          · have htop : st.d1 + 1 - (K - 1) = (st.d1 - (K - 1)) + 1 := by omega
            rw [htop]
            change frob (st.P1.V (st.d1 - (K - 1))) + a1 * st.P1.V ((st.d1 - (K - 1)) + 1) ≠ 0
            rw [hL1.2.2.1 _ (Nat.lt_succ_self _), mul_zero, IsField.add_zero]
            intro hf; exact hL1.2.1 (frob_eq_zero_iff.mp hf)
          · intro a ha
            cases a with
            | zero => omega
            | succ a' =>
                change frob (st.P1.V a') + a1 * st.P1.V (a' + 1) = 0
                rw [hL1.2.2.1 a' (by omega), hL1.2.2.1 (a' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
          · intro k hk
            cases k with
            | zero => omega
            | succ k' =>
                change frob (st.P1.N k') + a1 * st.P1.N (k' + 1) = 0
                rw [hN1 k' (by omega), hN1 (k' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
        · intro j hj
          rw [klDiscrepancy_addScale hV0 hN0 hV1 hN1 (by omega),
              klDiscrepancy_stepUpdate hV1 hN1]
          by_cases hjs : j.val = s
          · have hfin : j = ⟨s, hs⟩ := Fin.eq_of_val_eq hjs
            subst hfin
            rw [ha0_def, ha1_def]
            refine ⟨?_, IsCharTwoField.char_two (a1 * a1)⟩
            rw [IsField.mul_assoc, inv_mul_cancel ha1, IsField.mul_one, IsCharTwoField.char_two]
          · rcases hzeros j (by omega) with ⟨hz0, hz1⟩
            rw [hz0, hz1, frob_zero, mul_zero, mul_zero, IsField.add_zero]
            exact ⟨rfl, rfl⟩

/-- **Theorem (Kötter–Loidreau Loop Invariant Across All `s ≤ N` Iterations):** -/
theorem kl_run_invariant {N : Nat} (g r : Fin N → F) (K : Nat) :
    ∀ (s : Nat) (hs : s ≤ N), KLInvariant g r K s (klRun g r K s hs)
  | 0, _ => by
      unfold klRun klInit KLInvariant HasLeadingN HasLeadingV
      dsimp only
      refine ⟨⟨?_, ?_, ?_⟩, ⟨Nat.le_refl _, ?_, ?_, ?_⟩, by omega, fun j hj => by omega⟩
      · simp only [↓reduceIte]; exact fun h => IsField.zero_ne_one h.symm
      · intro k hk
        dsimp only
        have hne : k ≠ 0 := by omega
        rw [ite_neg' hne]
      · intro _ _; rfl
      · simp only [Nat.sub_self, ↓reduceIte]; exact fun h => IsField.zero_ne_one h.symm
      · intro k hk
        dsimp only
        have hne : k ≠ 0 := by omega
        rw [ite_neg' hne]
      · intro _ _; rfl
  | s + 1, hs =>
      klStep_preserves_invariant g r K s (by omega) (kl_run_invariant g r K s (by omega))

/-- Winning generator selection `d0 ≤ d1 ? P0 : P1` (`gabidulin_bitsliced_ct.rs:694-699`). -/
def klSelectWin (st : KLState F) : KLPair F :=
  if st.d0 ≤ st.d1 then st.P0 else st.P1

/-- **Theorem (Kötter–Loidreau Key Equation & Non-Zero Error Locator `N_win = V_win ∘ M ∧ V_win ≠ 0`):**
    After `r_used = K + 2 * t` steps (`t = (N - K) / 2`) on `r = gabidulinEncode g K M + e`
    with `HasRankAtMost t e`, the winning generator `win = (V_win, N_win)` satisfies:
    1. `HasDegLe win.V t` and `HasDegLe win.N (K + t - 1)` (zero truncation in `v_len = t + 1, n_len = K + t`);
    2. `∀ k, win.N k = linComp win.V t M k` (exact Ore key equation `N = V ∘ M`);
    3. `∃ a ≤ t, win.V a ≠ 0` (nonzero error locator)! -/
theorem kl_win_key_equation_and_nonzero {N K : Nat} (hK : 1 ≤ K) (hKN : K ≤ N)
    (g : Fin N → F) (hg : F2LinIndep g)
    (M : Nat → F) (hM : HasDegLe M (K - 1))
    (e : Fin N → F) (he : HasRankAtMost ((N - K) / 2) e) :
    let t := (N - K) / 2
    let rUsed := K + 2 * t
    let r : Fin N → F := fun i => gabidulinEncode g K M i + e i
    let st := klRun g r K rUsed (by omega)
    let win := klSelectWin st;
    HasDegLe win.V t ∧ HasDegLe win.N (K + t - 1) ∧
    (∀ k : Nat, win.N k = linComp win.V t M k) ∧
    (∃ a : Nat, a ≤ t ∧ win.V a ≠ 0) := by
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  let r : Fin N → F := fun i => gabidulinEncode g K M i + e i
  have hrle : rUsed ≤ N := by omega
  let st := klRun g r K rUsed hrle
  have hinv : KLInvariant g r K rUsed st := kl_run_invariant g r K rUsed hrle
  rcases hinv with ⟨hL0, hL1, hsum, hzeros⟩
  have hrUsed : rUsed = K + 2 * t := rfl
  let win := klSelectWin st
  -- Extract degree bounds, non-triviality, and vanishing discrepancies of `win`:
  have hwin_props :
      HasDegLe win.V t ∧ HasDegLe win.N (K + t - 1) ∧
      ((∃ a, a ≤ t ∧ win.V a ≠ 0) ∨ (∃ b, b ≤ K + t - 1 ∧ win.N b ≠ 0)) ∧
      (∀ j : Fin N, j.val < rUsed → linEval win.V t (r j) + linEval win.N (K + t - 1) (g j) = 0) := by
    dsimp only [win, klSelectWin]
    by_cases hle : st.d0 ≤ st.d1
    · simp only [hle, ↓reduceIte]
      have hd0_le : st.d0 ≤ K + t - 1 := by omega
      have hVt : HasDegLe st.P0.V t := fun a ha => hL0.2.2 a (by omega)
      have hNt : HasDegLe st.P0.N (K + t - 1) := fun k hk => hL0.2.1 k (by omega)
      refine ⟨hVt, hNt, Or.inr ⟨st.d0, hd0_le, hL0.1⟩, ?_⟩
      intro j hj
      have hz := (hzeros j hj).1
      unfold klDiscrepancy at hz
      have hV_eq : linEval st.P0.V t (r j) = linEval st.P0.V st.d0 (r j) := by
        by_cases htd : t ≤ st.d0
        · exact (linEval_eq_of_degLe hVt htd _).symm
        · exact linEval_eq_of_degLe (hasDegLe_V_of_leadingN hL0) (by omega) _
      rw [hV_eq, linEval_eq_of_degLe hL0.2.1 hd0_le]
      exact hz
    · simp only [hle, ↓reduceIte]
      have hd1_le : st.d1 ≤ K + t - 1 := by omega
      have hVt : HasDegLe st.P1.V t := fun a ha => hL1.2.2.1 a (by omega)
      have hNt : HasDegLe st.P1.N (K + t - 1) := fun k hk => hL1.2.2.2 k (by omega)
      refine ⟨hVt, hNt, Or.inl ⟨st.d1 - (K - 1), by omega, hL1.2.1⟩, ?_⟩
      intro j hj
      have hz := (hzeros j hj).2
      unfold klDiscrepancy at hz
      have hV_eq : linEval st.P1.V t (r j) = linEval st.P1.V st.d1 (r j) := by
        by_cases htd : t ≤ st.d1
        · exact (linEval_eq_of_degLe hVt htd _).symm
        · exact linEval_eq_of_degLe (hasDegLe_V_of_leadingV hL1) (by omega) _
      rw [hV_eq, linEval_eq_of_degLe hL1.2.2.2 hd1_le]
      exact hz
  rcases hwin_props with ⟨hVt, hNt, hwnz, hdisc⟩
  -- Build the key-equation residual `Q = linComp win.V t M + win.N` (degree `≤ t + K - 1`):
  let Q : Nat → F := fun k => linComp win.V t M k + win.N k
  have hQ_deg : HasDegLe Q (K + t - 1) := by
    intro k hk
    dsimp only [Q]
    rw [linComp_degLe win.V t hM k (by omega), hNt k hk, IsField.add_zero]
  -- Evaluate `Q(g_j) = win.V(e_j)` for every `j < rUsed`:
  have hQ_eval : ∀ j : Fin N, j.val < rUsed → linEval Q (K + t - 1) (g j) = linEval win.V t (e j) := by
    intro j hj
    dsimp only [Q]
    rw [linEval_add_poly]
    have hcomp_eq : linEval (linComp win.V t M) (K + t - 1) (g j) =
        linEval win.V t (gabidulinEncode g K M j) := by
      have heq : K + t - 1 = t + (K - 1) := by rw [Nat.add_comm K t, Nat.add_sub_assoc hK]
      rw [heq]
      exact linEval_comp win.V t hM (g j)
    rw [hcomp_eq]
    have hdj := hdisc j hj
    dsimp only [r] at hdj
    rw [linEval_eval_add] at hdj
    -- `(V(M(g_j)) + V(e_j)) + N(g_j) = 0 ⟹ V(M(g_j)) + N(g_j) = V(e_j)` in char 2!
    have hre : (linEval win.V t (gabidulinEncode g K M j) + linEval win.N (K + t - 1) (g j)) +
        linEval win.V t (e j) = 0 := by
      rw [IsField.add_assoc, IsField.add_comm (linEval win.N (K + t - 1) (g j)),
          ← IsField.add_assoc]
      exact hdj
    exact add_eq_zero_iff_eq_of_char_two.mp hre
  -- Build nonzero annihilator `Ψ` (deg `≤ t`) of `win.V(Span(basisE))`:
  rcases he with ⟨basisE, hspanE⟩
  rcases exists_subspace_annihilator (fun idx : Fin t => linEval win.V t (basisE idx)) with
    ⟨Ψ, dΨ, hdΨ_le, hΨ_lead, hΨ_deg, hΨ_ann⟩
  -- `H := Ψ ∘ Q` has `deg_q(H) ≤ dΨ + (K + t - 1) ≤ rUsed - 1` and vanishes on `g_0..g_{rUsed - 1}`!
  let H : Nat → F := linComp Ψ dΨ Q
  have hH_deg : HasDegLe H (rUsed - 1) := fun k hk => linComp_degLe Ψ dΨ hQ_deg k (by omega)
  have hH_roots : ∀ i : Fin rUsed, linEval H (rUsed - 1) (g ⟨i.val, by omega⟩) = 0 := by
    intro i
    rw [linEval_eq_of_degLe (linComp_degLe Ψ dΨ hQ_deg) (by omega),
        linEval_comp Ψ dΨ hQ_deg, hQ_eval ⟨i.val, by omega⟩ i.isLt]
    rcases hspanE ⟨i.val, by omega⟩ with ⟨ce, hce⟩
    rw [hce, linEval_f2LinComb]
    exact hΨ_ann _ ⟨ce, rfl⟩
  -- `g_0..g_{rUsed - 1}` are `𝔽₂`-linearly independent (sub-family of `g`):
  let gSub : Fin ((rUsed - 1) + 1) → F := fun i => g ⟨i.val, by omega⟩
  have hgSub_indep : F2LinIndep gSub := by
    intro c hc i
    let cFull : Fin N → Bool := fun j => if hj : j.val < rUsed then c ⟨j.val, by omega⟩ else false
    have hcomb : f2LinComb cFull g = f2LinComb c gSub := by
      have hpad : ∀ {m1 m2 : Nat} (hle : m1 ≤ m2) (v : Fin m2 → F) (cf : Fin m1 → Bool),
          f2LinComb (fun j : Fin m2 => if hj : j.val < m1 then cf ⟨j.val, hj⟩ else false) v =
            f2LinComb cf (fun j : Fin m1 => v ⟨j.val, by omega⟩) := by
        intro m1 m2 hle v cf
        induction m1 generalizing m2 with
        | zero =>
            simp only [Nat.not_lt_zero, ↓reduceDIte, f2LinComb]
            exact f2LinComb_zero v
        | succ m1' ih =>
            cases m2 with
            | zero => omega
            | succ m2' =>
                simp only [f2LinComb, Nat.zero_lt_succ, ↓reduceDIte]
                congr 1
                have htail := ih (by omega) (fun j => v j.succ) (fun j => cf j.succ)
                have hL : (fun j : Fin m2' => if hj : j.succ.val < m1' + 1 then cf ⟨j.succ.val, hj⟩ else false) =
                    (fun j : Fin m2' => if hj : j.val < m1' then cf (⟨j.val, hj⟩ : Fin m1').succ else false) := by
                  funext j
                  by_cases hj : j.val < m1'
                  · have hj' : j.succ.val < m1' + 1 := by simp [Fin.succ]; omega
                    simp only [hj, hj', ↓reduceDIte]; rfl
                  · have hj' : ¬ j.succ.val < m1' + 1 := by simp [Fin.succ]; omega
                    simp only [hj, hj', ↓reduceDIte]
                have hR : (fun j : Fin m1' => v ⟨j.succ.val, by omega⟩) =
                    (fun j : Fin m1' => v (⟨j.val, by omega⟩ : Fin m2').succ) := by
                  funext j; rfl
                rw [hL, hR]
                exact htail
      have hru_eq : (rUsed - 1) + 1 = rUsed := by omega
      have hcf_eq : cFull = fun j : Fin N =>
          if hj : j.val < (rUsed - 1) + 1 then c ⟨j.val, hj⟩ else false := by
        funext j
        dsimp only [cFull]
        by_cases h1 : j.val < rUsed
        · have h2 : j.val < (rUsed - 1) + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ j.val < (rUsed - 1) + 1 := by omega
          simp [h1, h2]
      rw [hcf_eq]
      exact hpad (by omega) g c
    have h0 : f2LinComb cFull g = 0 := by rw [hcomb]; exact hc
    have hi := hg cFull h0 ⟨i.val, by omega⟩
    dsimp only [cFull] at hi
    have hlt : i.val < rUsed := by omega
    simp [hlt] at hi
    exact hi
  have hH_zero : ∀ k, H k = 0 :=
    linPoly_zero_of_indep_roots (rUsed - 1) H gSub hH_deg hgSub_indep (fun i => hH_roots ⟨i.val, by omega⟩)
  -- Since `Ψ ≠ 0` and `H = Ψ ∘ Q = 0`, we deduce `Q = 0`, i.e., `win.N = linComp win.V t M`!
  have hQ_zero : ∀ k, Q k = 0 := Classical.byContradiction fun hne => by
    have hex : ∃ k, Q k ≠ 0 := Classical.byContradiction fun hall => by
      apply hne; intro k
      exact Classical.byContradiction fun hk => hall ⟨k, hk⟩
    rcases exists_exact_top_deg (K + t - 1) Q hQ_deg hex with ⟨dQ, _, hQ_lead, hQ_d⟩
    exact linComp_ne_zero hΨ_lead hQ_lead hQ_d (hH_zero (dΨ + dQ))
  have hKeyEq : ∀ k, win.N k = linComp win.V t M k := fun k =>
    (add_eq_zero_iff_eq_of_char_two.mp (hQ_zero k)).symm
  -- Finally, `win.V ≠ 0` (otherwise `win.N = 0 ∘ M = 0`, contradicting `hwnz`!):
  have hV_nz : ∃ a, a ≤ t ∧ win.V a ≠ 0 := by
    rcases hwnz with hV | ⟨b, _, hNb⟩
    · exact hV
    · exact Classical.byContradiction fun hnoV => by
        have hVz : ∀ a, win.V a = 0 := by
          intro a
          by_cases ha : a ≤ t
          · exact Classical.byContradiction fun hne => hnoV ⟨a, ha, hne⟩
          · exact hVt a (by omega)
        have hCompZ : ∀ dA k, linComp win.V dA M k = 0 := by
          intro dA
          induction dA with
          | zero => intro k; simp [linComp, hVz 0, zero_mul]
          | succ m ih => intro k; simp [linComp, ih k, hVz (m + 1), zero_mul, IsField.add_zero]
        have : win.N b = 0 := by rw [hKeyEq b, hCompZ t b]
        exact hNb this
  exact ⟨hVt, hNt, hKeyEq, hV_nz⟩

/-! ### Constant-Time Frobenius Left-Shift Normalization (`gabidulin_bitsliced_ct.rs:702-710`) -/

/-- Single conditional left-shift pass: if `P.V t = 0`, shift both `(V, N)` by `x^{[1]}`. -/
noncomputable def frobNormStep (t : Nat) (P : KLPair F) : KLPair F :=
  open Classical in
  if P.V t = 0 then { V := linFrobShift P.V, N := linFrobShift P.N } else P

/-- `passes` iterations of conditional Frobenius left-shift normalization (`passes = t`). -/
noncomputable def frobNormalize (t : Nat) : Nat → KLPair F → KLPair F
  | 0, P => P
  | k + 1, P => frobNormalize t k (frobNormStep t P)

/-- **Theorem (`t`-Pass Frobenius Left-Shift Normalization Soundness — `gabidulin_bitsliced_ct.rs:702-710`):**
    Starting from ANY pair `(V, N)` with `HasDegLe V t`, `N = linComp V t M`, and `∃ a ≤ t, V a ≠ 0`:
    after `t` fixed passes of `frobNormStep`, the output `(V', N')` satisfies:
    1. **`V' t ≠ 0`** (guaranteed nonzero top coefficient for Ore `q`-division!),
    2. `HasDegLe V' t`, and
    3. **`N' = linComp V' t M`** (key equation preserved identically!). -/
theorem frobNormalize_sound {t : Nat} {M : Nat → F} :
    ∀ (steps : Nat) (P : KLPair F),
      HasDegLe P.V t → (∀ k, P.N k = linComp P.V t M k) →
      (∃ a : Nat, a ≤ t ∧ t - a ≤ steps ∧ P.V a ≠ 0) →
      let P' := frobNormalize t steps P;
      P'.V t ≠ 0 ∧ HasDegLe P'.V t ∧ (∀ k, P'.N k = linComp P'.V t M k)
  | 0, P, hVt, hKey, ⟨a, hat, hdiff, hVa⟩ => by
      have ha : a = t := by omega
      subst ha
      exact ⟨hVa, hVt, hKey⟩
  | steps + 1, P, hVt, hKey, ⟨a, hat, hdiff, hVa⟩ => by
      simp only [frobNormalize, frobNormStep]
      by_cases htop : P.V t = 0
      · simp only [htop, ↓reduceIte]
        have ha_lt : a < t := Classical.byContradiction fun hge => by
          have : a = t := by omega
          subst this; exact hVa htop
        have hVt' : HasDegLe (linFrobShift P.V) t := by
          intro k hk
          cases k with
          | zero => omega
          | succ k' =>
              change frob (P.V k') = 0
              by_cases hkt : k' = t
              · subst hkt; rw [htop, frob_zero]
              · rw [hVt k' (by omega), frob_zero]
        have hKey' : ∀ k, linFrobShift P.N k = linComp (linFrobShift P.V) t M k := by
          intro k
          have hPN : P.N = linComp P.V t M := funext hKey
          rw [hPN, linFrobShift_linComp P.V t M k]
          -- Drop degree `t + 1` term since `linFrobShift P.V (t + 1) = frob (P.V t) = 0`:
          change linComp (linFrobShift P.V) t M k +
            linFrobShift P.V (t + 1) * (if t + 1 ≤ k then frobPow (t + 1) (M (k - (t + 1))) else 0) =
            linComp (linFrobShift P.V) t M k
          have h0 : linFrobShift P.V (t + 1) = 0 := by
            change frob (P.V t) = 0; rw [htop, frob_zero]
          rw [h0, zero_mul, IsField.add_zero]
        have hVa' : linFrobShift P.V (a + 1) ≠ 0 := by
          change frob (P.V a) ≠ 0
          intro hf; exact hVa (frob_eq_zero_iff.mp hf)
        exact frobNormalize_sound steps { V := linFrobShift P.V, N := linFrobShift P.N }
          hVt' hKey' ⟨a + 1, by omega, by omega, hVa'⟩
      · simp only [htop, ↓reduceIte]
        exact frobNormalize_sound steps P hVt hKey ⟨t, Nat.le_refl t, by omega, htop⟩

/-! ### Exact Ore `q`-Division Back-Substitution (`gabidulin_bitsliced_ct.rs:724-744`) -/

/-- Exact Ore `q`-division back-substitution from `j = K - 1` down to `0`
    (`gabidulin_bitsliced_ct.rs:724-744`), parameterized by Frobenius order `m`. -/
def oreBacksubSum (V mu : Nat → F) (t j : Nat) : Nat → F
  | 0 => 0
  | a + 1 => oreBacksubSum V mu t j a + V a * frobPow a (mu (t + j - a))

def oreQDivStep (m t : Nat) (V N : Nat → F) (mu : Nat → F) (j : Nat) : Nat → F :=
  let invShift := (m - t % m) % m
  let rhs := N (t + j) + oreBacksubSum V mu t j t
  let mj := frobPow invShift ((V t)⁻¹ * rhs)
  fun idx => if idx = j then mj else mu idx

/-- Back-substitution loop `j = rem - 1` down to `0`, matching `for j in (0..k_g).rev()`. -/
def oreQDivLoop (m t : Nat) (V N : Nat → F) : Nat → (Nat → F) → (Nat → F)
  | 0, mu => mu
  | rem + 1, mu => oreQDivLoop m t V N rem (oreQDivStep m t V N mu rem)

def oreQDivBacksub (m K t : Nat) (V N : Nat → F) : Nat → F :=
  oreQDivLoop m t V N K (fun _ => 0)

private theorem linComp_eq_backsubSum (V M : Nat → F) (t j : Nat) :
    ∀ a : Nat, a ≤ t →
      linComp V a M (t + j) = oreBacksubSum V M t j a + V a * frobPow a (M (t + j - a))
  | 0, _ => by
      simp [linComp, oreBacksubSum, frobPow, IsField.zero_add]
  | a + 1, ha => by
      simp only [linComp, oreBacksubSum]
      rw [linComp_eq_backsubSum V M t j a (by omega)]
      have hle : a + 1 ≤ t + j := by omega
      simp only [hle, ↓reduceIte]

private theorem oreBacksubSum_congr (V mu1 mu2 : Nat → F) (t j : Nat) :
    ∀ a : Nat, a ≤ t →
      (∀ idx, j < idx → mu1 idx = mu2 idx) →
      oreBacksubSum V mu1 t j a = oreBacksubSum V mu2 t j a
  | 0, _, _ => rfl
  | a + 1, ha, hagree => by
      simp only [oreBacksubSum]
      rw [oreBacksubSum_congr V mu1 mu2 t j a (by omega) hagree,
          hagree (t + j - a) (by omega)]

/-- **Theorem (Exact Ore `q`-Division Back-Substitution — `gabidulin_bitsliced_ct.rs:724-744`):**
    For ANY characteristic-2 field `F` of Frobenius order `m ≥ 1` (`∀ x, frobPow m x = x`),
    ANY normalized error locator `V` (`V t ≠ 0`), and ANY message polynomial `M` (`HasDegLe M (K - 1)`),
    `oreQDivBacksub m K t V (linComp V t M)` recovers `M` **EXACTLY** at every coefficient! -/
theorem oreQDivBacksub_exact {m K t : Nat} (hK : 1 ≤ K) (hm : 1 ≤ m) (hord : ∀ x : F, frobPow m x = x)
    (V M : Nat → F) (hVt_nz : V t ≠ 0) (hM : HasDegLe M (K - 1)) :
    ∀ idx : Nat, oreQDivBacksub m K t V (linComp V t M) idx = M idx := by
  have hloop : ∀ (rem : Nat) (mu : Nat → F),
      rem ≤ K → (∀ idx, rem ≤ idx → mu idx = M idx) →
      ∀ idx, oreQDivLoop m t V (linComp V t M) rem mu idx = M idx := by
    intro rem
    induction rem with
    | zero =>
        intro mu _ hagree idx
        exact hagree idx (Nat.zero_le idx)
    | succ r ih =>
        intro mu hr hagree idx
        simp only [oreQDivLoop]
        apply ih (oreQDivStep m t V (linComp V t M) mu r) (by omega)
        intro k hk
        unfold oreQDivStep
        by_cases hkr : k = r
        · subst hkr
          simp only [↓reduceIte]
          rw [linComp_eq_backsubSum V M t k t (Nat.le_refl t), Nat.add_sub_cancel_left]
          have hsum_eq : oreBacksubSum V mu t k t = oreBacksubSum V M t k t :=
            oreBacksubSum_congr V mu M t k t (Nat.le_refl t) (fun idx hidx => hagree idx (by omega))
          rw [hsum_eq, IsField.add_comm (oreBacksubSum V M t k t) (V t * frobPow t (M k)),
              IsField.add_assoc, IsCharTwoField.char_two (oreBacksubSum V M t k t), IsField.add_zero,
              ← IsField.mul_assoc, inv_mul_cancel hVt_nz, IsField.one_mul]
          exact frobPow_inv_shift hm hord t (M k)
        · simp only [hkr, ↓reduceIte]
          exact hagree k (by omega)
  unfold oreQDivBacksub
  apply hloop K (fun _ => 0) (Nat.le_refl K)
  intro idx hidx
  symm
  exact hM idx (by omega)

/-- Complete concrete Kötter–Loidreau Gabidulin decoder matching `gabidulin_bitsliced_ct.rs:585-745`:
    1. Run `r_used = K + 2*t` iterations of the 2-generator Kötter–Loidreau loop (`klRun`);
    2. Select winning generator `d0 ≤ d1 ? P0 : P1` (`klSelectWin`);
    3. Normalize degree via `t` conditional Frobenius left-shifts (`frobNormalize`);
    4. Extract message coefficients via Ore `q`-division back-substitution (`oreQDivBacksub`). -/
noncomputable def klDecode {N : Nat} (m K : Nat) (g r : Fin N → F) : Nat → F :=
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  if h : rUsed ≤ N then
    let st := klRun g r K rUsed h
    let win := klSelectWin st
    let norm := frobNormalize t t win
    oreQDivBacksub m K t norm.V norm.N
  else
    fun _ => 0

/-- **MASTER BRIDGE 4 THEOREM (`gabidulin_bitsliced_ct.rs` ↔ `AliquotZeroDFR.gabidulin_unique_decoding_zero_dfr`):**
    For ANY characteristic-2 field `F` of Frobenius order `m ≥ 1` (specifically `GF(2^{151})/0x9`
    and `GF(2^{173})/0x125`), ANY Gabidulin `[N, K]` code (`1 ≤ K ≤ N`, `t = (N - K)/2`) over
    any `𝔽₂`-linearly independent basis `g : Fin N → F`, ANY message polynomial `M` (`HasDegLe M (K - 1)`),
    and ANY error vector `e` of rank `≤ t` (in particular EVERY `Aliquot-Rank-v5` / `Aliquot-v6-Dual-Cat1`
    decryption error `R E_A + E_1 X + E_2` with `d_A d_B + d_2 ≤ t`):
    1. `GabidulinCode g K` satisfies `AliquotZeroDFR.IsMRDCode N K` (discharging the abstract
       hypothesis of `AliquotZeroDFR.gabidulin_unique_decoding_zero_dfr`);
    2. Concrete Kötter–Loidreau decoding `klDecode m K g (gabidulinEncode g K M + e)` recovers `M`
       **IDENTICALLY** (`DFR = 0`);
    3. By `AliquotZeroDFR.gabidulin_unique_decoding_zero_dfr`, `(gabidulinEncode g K M, e)` is the
       **UNIQUE** codeword-error decomposition of the received word within radius `t`! -/
theorem gabidulin_kl_decoder_mrd_bridge_zero_dfr {N K m : Nat}
    (hK : 1 ≤ K) (hKN : K ≤ N) (hm : 1 ≤ m) (hord : ∀ x : F, frobPow m x = x)
    (g : Fin N → F) (hg : F2LinIndep g)
    (M : Nat → F) (hM : HasDegLe M (K - 1))
    (e : Fin N → F) (he : HasRankAtMost ((N - K) / 2) e) :
    IsMRDCode N K (GabidulinCode g K) ∧
    (∀ idx : Nat, klDecode m K g (fun i => gabidulinEncode g K M i + e i) idx = M idx) ∧
    (∀ (c2 e2 : Fin N → F),
      GabidulinCode g K c2 → HasRankAtMost ((N - K) / 2) e2 →
      (fun i => gabidulinEncode g K M i + e i) = (fun i => c2 i + e2 i) →
      gabidulinEncode g K M = c2 ∧ e = e2) := by
  have hMRD : IsMRDCode N K (GabidulinCode g K) := gabidulinCode_isMRDCode hK hKN g hg
  refine ⟨hMRD, ?_, ?_⟩
  · intro idx
    unfold klDecode
    have hrle : K + 2 * ((N - K) / 2) ≤ N := by omega
    simp only [hrle, ↓reduceDIte]
    rcases kl_win_key_equation_and_nonzero hK hKN g hg M hM e he with
      ⟨hVt, _, hKey, ⟨a, hat, hVa⟩⟩
    have hnorm := frobNormalize_sound ((N - K) / 2)
      (klSelectWin (klRun g (fun i => gabidulinEncode g K M i + e i) K (K + 2 * ((N - K) / 2)) hrle))
      hVt hKey ⟨a, hat, by omega, hVa⟩
    dsimp only at hnorm
    have hNeq : (frobNormalize ((N - K) / 2) ((N - K) / 2)
        (klSelectWin (klRun g (fun i => gabidulinEncode g K M i + e i) K (K + 2 * ((N - K) / 2)) hrle))).N =
        linComp (frobNormalize ((N - K) / 2) ((N - K) / 2)
          (klSelectWin (klRun g (fun i => gabidulinEncode g K M i + e i) K (K + 2 * ((N - K) / 2)) hrle))).V
          ((N - K) / 2) M := funext hnorm.2.2
    rw [hNeq]
    exact oreQDivBacksub_exact hK hm hord _ M hnorm.1 hM idx
  · intro c2 e2 hc2 he2 heq
    exact gabidulin_unique_decoding_zero_dfr hMRD (Nat.le_refl _) ⟨M, hM, rfl⟩ hc2 he he2 heq

/-- **Corollary (`Aliquot-v6-Dual-Cat1` `K = 1` Subcode Embedding in `[150, 2]` — Closing the `rankV6Cat1` Bridge):**
    In `aliquot_dual_v6.rs:163-165,220-223` / `h4_4_noise_xx_rs/src/aliquot_rank_v5.rs:494-509`, `Aliquot-v6-Dual-Cat1` encodes a 128-bit
    payload `m₀ ∈ GF(2^{151})` as `M = (m₀, 0)` inside the executed `[150, 2], t = 74` Gabidulin code
    (`m = 151, RED = 0x9`), whereas `AliquotZeroDFR.rankV6Cat1` lists `K = 1, t = 74`.
    This theorem formally bridges BOTH:
    1. `(150 - 1) / 2 = (150 - 2) / 2 = 74` (identical decoding radius `t = 74`);
    2. Encoding `(m₀, 0)` in `[150, 2]` equals the `[150, 1]` codeword `i ↦ m₀ * g i` bit-for-bit;
    3. For every error `e` of rank `≤ 74`, `klDecode 151 2 g` recovers `M 0 = m₀` and `M 1 = 0`
       with exact `DFR = 0`! -/
theorem aliquot_v6_cat1_k1_in_150_2_subcode_bridge
    (hord : ∀ x : F, frobPow 151 x = x)
    (g : Fin 150 → F) (hg : F2LinIndep g)
    (m₀ : F) (e : Fin 150 → F) (he : HasRankAtMost 74 e) :
    let M : Nat → F := fun k => if k = 0 then m₀ else 0;
    ((150 - 1) / 2 = 74 ∧ (150 - 2) / 2 = 74) ∧
    (gabidulinEncode g 2 M = gabidulinEncode g 1 M) ∧
    (∀ i : Fin 150, gabidulinEncode g 2 M i = m₀ * g i) ∧
    (klDecode 151 2 g (fun i => gabidulinEncode g 2 M i + e i) 0 = m₀ ∧
     klDecode 151 2 g (fun i => gabidulinEncode g 2 M i + e i) 1 = 0) := by
  let M : Nat → F := fun k => if k = 0 then m₀ else 0
  have hM2 : HasDegLe M 1 := by
    intro k hk
    dsimp only [M]
    have hne : k ≠ 0 := by omega
    rw [ite_neg' hne]
  have henc_eq : gabidulinEncode g 2 M = gabidulinEncode g 1 M := by
    funext i
    unfold gabidulinEncode
    change linEval M 0 (g i) + M 1 * frobPow 1 (g i) = linEval M 0 (g i)
    have hM1 : M 1 = 0 := rfl
    rw [hM1, zero_mul, IsField.add_zero]
  have henc_pt : ∀ i : Fin 150, gabidulinEncode g 2 M i = m₀ * g i := by
    intro i; rw [henc_eq]; simp [gabidulinEncode, linEval, M]
  have hdec := (gabidulin_kl_decoder_mrd_bridge_zero_dfr (N := 150) (K := 2) (m := 151)
    (by decide) (by decide) (by decide) hord g hg M hM2 e he).2.1
  exact ⟨⟨rfl, rfl⟩, henc_eq, henc_pt, ⟨by simpa [M] using hdec 0, by simpa [M] using hdec 1⟩⟩

/-! ### Exact Truncated Bit-Sliced `v_len/n_len` + Tracked `u`-Slot Loop Equivalence
    (`gabidulin_bitsliced_ct.rs:595-699`) -/

/-- Truncate a `KLPair` to window `(lv, ln)` matching `lane4_vn_mask(lv, ln)` (`gabidulin_bitsliced_ct.rs:639-644`). -/
def klMaskPair (lv ln : Nat) (P : KLPair F) : KLPair F :=
  { V := fun a => if a < lv then P.V a else 0
    N := fun b => if b < ln then P.N b else 0 }

/-- Truncated bit-sliced Kötter–Loidreau state storing finite-window `(P0, P1)` AND tracked
    discrepancy arrays `(u0, u1)` matching `Lane4` slots `u_off + j` (`gabidulin_bitsliced_ct.rs:595-691`). -/
structure KLTruncState (F : Type u) (N : Nat) where
  P0 : KLPair F
  P1 : KLPair F
  u0 : Fin N → F
  u1 : Fin N → F
  d0 : Nat
  d1 : Nat

/-- Exact initialization of `p0`, `p1` (`v, n, u` slots) (`gabidulin_bitsliced_ct.rs:595-604`). -/
def klTruncInit {N : Nat} (g r : Fin N → F) (K : Nat) : KLTruncState F N :=
  { P0 := { V := fun _ => 0, N := fun k => if k = 0 then 1 else 0 }
    P1 := { V := fun k => if k = 0 then 1 else 0, N := fun _ => 0 }
    u0 := g
    u1 := r
    d0 := 0
    d1 := K - 1 }

/-- Exact truncated bit-sliced step matching `gabidulin_bitsliced_ct.rs:615-691` line-for-line:
    - Reads discrepancies `(a0, a1)` from tracked `u`-slots (`u0 i`, `u1 i`), NOT `linEval`;
    - Applies `vn_prev_mask`, `vn_shift_mask`, `vn_next_mask` (`v_len = t + 1, n_len = K + t`);
    - Updates `u_dst <- u_dst + alpha * u_src` and `u_src <- u_src^2 + u_src_i * u_src`! -/
noncomputable def klTruncStep {N : Nat} (K t : Nat) (i : Fin N) (st : KLTruncState F N) : KLTruncState F N :=
  open Classical in
  let vLen := t + 1
  let nLen := K + t
  let a0 := st.u0 i
  let a1 := st.u1 i
  let nz0 : Bool := decide (a0 ≠ 0)
  let nz1 : Bool := decide (a1 ≠ 0)
  let d0_le_d1 : Bool := decide (st.d0 ≤ st.d1)
  let shift0 : Bool := nz0 && ((!nz1) || d0_le_d1)
  let shift1 : Bool := nz1 && ((!nz0) || (!d0_le_d1))
  let any_shift : Bool := shift0 || shift1
  let elim : Bool := nz0 && nz1
  let u_src := if shift0 then a0 else a1
  let u_dst := if shift0 then a1 else a0
  let alpha := if elim then u_dst * u_src⁻¹ else 0
  let lv := min (i.val + 1) vLen
  let ln := min (i.val + 1) nLen
  let lvNext := min (i.val + 2) vLen
  let lnNext := min (i.val + 2) nLen
  let src0 := klMaskPair lv ln (if shift0 then st.P0 else st.P1)
  let dst0 := klMaskPair lvNext lnNext (if shift0 then st.P1 else st.P0)
  let uSrc0 := if shift0 then st.u0 else st.u1
  let uDst0 := if shift0 then st.u1 else st.u0
  -- Step A: `dst <- dst + alpha * src` (masked by `act_prev_mask`)
  let dst1 := klPairAddScale dst0 src0 alpha
  let uDst1 : Fin N → F := fun j => uDst0 j + alpha * uSrc0 j
  -- Step B: `src <- (x^[1] + u_src * x^[0]) ∘ src` (masked by `vn_shift_mask` / `vn_next_mask`)
  let srcSh := klMaskPair (lvNext - 1) (lnNext - 1) src0
  let srcNxt : KLPair F :=
    klMaskPair lvNext lnNext
      { V := fun a => linFrobShift srcSh.V a + u_src * src0.V a
        N := fun b => linFrobShift srcSh.N b + u_src * src0.N b }
  let src1 := if any_shift then srcNxt else src0
  let uSrc1 : Fin N → F :=
    if any_shift then fun j => frob (uSrc0 j) + u_src * uSrc0 j else uSrc0
  { P0 := if shift0 then src1 else dst1
    P1 := if shift0 then dst1 else src1
    u0 := if shift0 then uSrc1 else uDst1
    u1 := if shift0 then uDst1 else uSrc1
    d0 := st.d0 + if shift0 then 1 else 0
    d1 := st.d1 + if shift1 then 1 else 0 }

/-- Run `klTruncStep` for `steps ≤ N` iterations `i = 0, ..., steps - 1`. -/
noncomputable def klTruncRun {N : Nat} (g r : Fin N → F) (K t : Nat) :
    (steps : Nat) → steps ≤ N → KLTruncState F N
  | 0, _ => klTruncInit g r K
  | s + 1, hs => klTruncStep K t ⟨s, by omega⟩ (klTruncRun g r K t s (by omega))

/-- Winning generator selection on the truncated bit-sliced state (`gabidulin_bitsliced_ct.rs:694-699`). -/
def klTruncSelectWin {N : Nat} (st : KLTruncState F N) : KLPair F :=
  if st.d0 ≤ st.d1 then st.P0 else st.P1

/-- Complete truncated bit-sliced tracked-`u` decoder matching `gabidulin_bitsliced_ct.rs:585-745`. -/
noncomputable def klTruncDecode {N : Nat} (m K : Nat) (g r : Fin N → F) : Nat → F :=
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  if h : rUsed ≤ N then
    let st := klTruncRun g r K t rUsed h
    let win := klTruncSelectWin st
    let norm := frobNormalize t t win
    oreQDivBacksub m K t norm.V norm.N
  else
    fun _ => 0

private theorem klMaskPair_eq_self {P : KLPair F} {lv ln : Nat}
    (hV : ∀ a, lv ≤ a → P.V a = 0) (hN : ∀ b, ln ≤ b → P.N b = 0) :
    klMaskPair lv ln P = P := by
  cases P with
  | mk V N =>
      unfold klMaskPair
      congr 1
      · funext a
        by_cases ha : a < lv
        · simp only [ha, ↓reduceIte]
        · rw [ite_neg' ha]; exact (hV a (by omega)).symm
      · funext b
        by_cases hb : b < ln
        · simp only [hb, ↓reduceIte]
        · rw [ite_neg' hb]; exact (hN b (by omega)).symm

private theorem klPair_step_mask_eq {P : KLPair F} {lv ln lvN lnN : Nat}
    (hV : ∀ a, lv ≤ a → P.V a = 0) (hN : ∀ b, ln ≤ b → P.N b = 0)
    (hVsh : ∀ a, lvN - 1 ≤ a → P.V a = 0) (hNsh : ∀ b, lnN - 1 ≤ b → P.N b = 0)
    (hVnext : ∀ a, lvN ≤ a → P.V a = 0) (hNnext : ∀ b, lnN ≤ b → P.N b = 0)
    (h1v : 1 ≤ lvN) (h1n : 1 ≤ lnN) (u : F) :
    let src0 := klMaskPair lv ln P
    let srcSh := klMaskPair (lvN - 1) (lnN - 1) src0;
    klMaskPair lvN lnN
      { V := fun a => linFrobShift srcSh.V a + u * src0.V a
        N := fun b => linFrobShift srcSh.N b + u * src0.N b } =
    klPairStepUpdate u P := by
  dsimp only
  rw [klMaskPair_eq_self hV hN, klMaskPair_eq_self hVsh hNsh]
  apply klMaskPair_eq_self
  · intro a ha
    cases a with
    | zero => omega
    | succ a' =>
        change frob (P.V a') + u * P.V (a' + 1) = 0
        rw [hVsh a' (by omega), hVnext (a' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
  · intro b hb
    cases b with
    | zero => omega
    | succ b' =>
        change frob (P.N b') + u * P.N (b' + 1) = 0
        rw [hNsh b' (by omega), hNnext (b' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]

/-- Exact simulation invariant between `klTruncRun` (fixed-window `v_len = t + 1, n_len = K + t`
    + incremental `u`-slot update) and mathematical `klRun`. -/
def KLTruncRefines {N : Nat} (g r : Fin N → F) (K t s : Nat)
    (st : KLState F) (stT : KLTruncState F N) : Prop :=
  stT.d0 = st.d0 ∧
  stT.d1 = st.d1 ∧
  HasDegLe st.P0.V s ∧ HasDegLe st.P0.N s ∧
  HasDegLe st.P1.V s ∧ HasDegLe st.P1.N s ∧
  (∀ j : Fin N, s ≤ j.val →
    stT.u0 j = klDiscrepancy st.P0 st.d0 (g j) (r j) ∧
    stT.u1 j = klDiscrepancy st.P1 st.d1 (g j) (r j)) ∧
  (st.d0 ≤ K + t - 1 → stT.P0 = st.P0) ∧
  (st.d1 ≤ K + t - 1 → stT.P1 = st.P1)

open Classical in
private theorem klTruncStep_refines {N : Nat} (g r : Fin N → F) {K t : Nat} (hK : 1 ≤ K)
    (s : Nat) (hs : s < N) {st : KLState F} {stT : KLTruncState F N}
    (hinv : KLInvariant g r K s st)
    (href : KLTruncRefines g r K t s st stT) :
    KLTruncRefines g r K t (s + 1) (klStep g r ⟨s, hs⟩ st) (klTruncStep K t ⟨s, hs⟩ stT) := by
  rcases hinv with ⟨hL0, hL1, _, _⟩
  rcases href with ⟨hd0, hd1, hV0s, hN0s, hV1s, hN1s, hu_eq, hP0_eq, hP1_eq⟩
  have hV0 := hasDegLe_V_of_leadingN hL0
  have hN0 := hL0.2.1
  have hV1 := hasDegLe_V_of_leadingV hL1
  have hN1 := hL1.2.2.2
  have hu_s := hu_eq ⟨s, hs⟩ (Nat.le_refl s)
  unfold klStep klTruncStep
  dsimp only
  rw [hd0, hd1, hu_s.1, hu_s.2]
  generalize ha0_def : klDiscrepancy st.P0 st.d0 (g ⟨s, hs⟩) (r ⟨s, hs⟩) = a0
  generalize ha1_def : klDiscrepancy st.P1 st.d1 (g ⟨s, hs⟩) (r ⟨s, hs⟩) = a1
  -- Helpers for polynomial degree bounds after step:
  have hdeg_add : ∀ {A B : Nat → F} {d : Nat} (c : F),
      HasDegLe A d → HasDegLe B d → HasDegLe (fun k => A k + c * B k) (d + 1) := by
    intro A B d c hA hB k hk
    dsimp only
    rw [hA k (by omega), hB k (by omega), mul_zero, IsField.add_zero]
  have hdeg_step : ∀ {A : Nat → F} {d : Nat} (u : F),
      HasDegLe A d → HasDegLe (linStepUpdate u A) (d + 1) := by
    intro A d u hA k hk
    cases k with
    | zero => omega
    | succ k' =>
        change frob (A k') + u * A (k' + 1) = 0
        rw [hA k' (by omega), hA (k' + 1) (by omega), frob_zero, mul_zero, IsField.add_zero]
  have hP0_add0 : klPairAddScale st.P0 st.P1 0 = st.P0 := by
    cases h : st.P0 with | mk V N => unfold klPairAddScale; congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
  have hP1_add0 : klPairAddScale st.P1 st.P0 0 = st.P1 := by
    cases h : st.P1 with | mk V N => unfold klPairAddScale; congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
  have hP0_mask : ∀ (lv ln : Nat), s + 1 ≤ lv → s + 1 ≤ ln → st.d0 ≤ K + t - 1 →
      klMaskPair (min lv (t + 1)) (min ln (K + t)) stT.P0 = st.P0 := by
    intro lv ln hlv hln hd0_le
    rw [hP0_eq hd0_le]
    apply klMaskPair_eq_self
    · intro a ha
      by_cases h1 : a < lv
      · exact hL0.2.2 a (by omega)
      · exact hV0s a (by omega)
    · intro b hb
      by_cases h1 : b < ln
      · exact hN0 b (by omega)
      · exact hN0s b (by omega)
  have hP1_mask : ∀ (lv ln : Nat), s + 1 ≤ lv → s + 1 ≤ ln → st.d1 ≤ K + t - 1 →
      klMaskPair (min lv (t + 1)) (min ln (K + t)) stT.P1 = st.P1 := by
    intro lv ln hlv hln hd1_le
    rw [hP1_eq hd1_le]
    apply klMaskPair_eq_self
    · intro a ha
      by_cases h1 : a < lv
      · exact hL1.2.2.1 a (by omega)
      · exact hV1s a (by omega)
    · intro b hb
      by_cases h1 : b < ln
      · exact hN1 b (by omega)
      · exact hN1s b (by omega)
  have hP0_step_eq : ∀ u : F, st.d0 + 1 ≤ K + t - 1 →
      let lv := min (s + 1) (t + 1)
      let ln := min (s + 1) (K + t)
      let lvN := min (s + 2) (t + 1)
      let lnN := min (s + 2) (K + t)
      let src0 := klMaskPair lv ln stT.P0
      let srcSh := klMaskPair (lvN - 1) (lnN - 1) src0;
      klMaskPair lvN lnN
        { V := fun a => linFrobShift srcSh.V a + u * src0.V a
          N := fun b => linFrobShift srcSh.N b + u * src0.N b } =
      klPairStepUpdate u st.P0 := by
    intro u hd0_le
    dsimp only
    rw [hP0_eq (by omega)]
    apply klPair_step_mask_eq
    · intro a ha
      by_cases h1 : a < s + 1
      · exact hL0.2.2 a (by omega)
      · exact hV0s a (by omega)
    · intro b hb
      by_cases h1 : b < s + 1
      · exact hN0 b (by omega)
      · exact hN0s b (by omega)
    · intro a ha
      by_cases h1 : a < s + 1
      · exact hL0.2.2 a (by omega)
      · exact hV0s a (by omega)
    · intro b hb
      by_cases h1 : b < s + 1
      · exact hN0 b (by omega)
      · exact hN0s b (by omega)
    · intro a ha
      by_cases h1 : a < s + 2
      · exact hL0.2.2 a (by omega)
      · exact hV0s a (by omega)
    · intro b hb
      by_cases h1 : b < s + 2
      · exact hN0 b (by omega)
      · exact hN0s b (by omega)
    · omega
    · omega
  have hP1_step_eq : ∀ u : F, st.d1 + 1 ≤ K + t - 1 →
      let lv := min (s + 1) (t + 1)
      let ln := min (s + 1) (K + t)
      let lvN := min (s + 2) (t + 1)
      let lnN := min (s + 2) (K + t)
      let src0 := klMaskPair lv ln stT.P1
      let srcSh := klMaskPair (lvN - 1) (lnN - 1) src0;
      klMaskPair lvN lnN
        { V := fun a => linFrobShift srcSh.V a + u * src0.V a
          N := fun b => linFrobShift srcSh.N b + u * src0.N b } =
      klPairStepUpdate u st.P1 := by
    intro u hd1_le
    have hd1K := hL1.1
    dsimp only
    rw [hP1_eq (by omega)]
    apply klPair_step_mask_eq
    · intro a ha
      by_cases h1 : a < s + 1
      · exact hL1.2.2.1 a (by omega)
      · exact hV1s a (by omega)
    · intro b hb
      by_cases h1 : b < s + 1
      · exact hN1 b (by omega)
      · exact hN1s b (by omega)
    · intro a ha
      by_cases h1 : a < s + 1
      · exact hL1.2.2.1 a (by omega)
      · exact hV1s a (by omega)
    · intro b hb
      by_cases h1 : b < s + 1
      · exact hN1 b (by omega)
      · exact hN1s b (by omega)
    · intro a ha
      by_cases h1 : a < s + 2
      · exact hL1.2.2.1 a (by omega)
      · exact hV1s a (by omega)
    · intro b hb
      by_cases h1 : b < s + 2
      · exact hN1 b (by omega)
      · exact hN1s b (by omega)
    · omega
    · omega
  by_cases ha0 : a0 = 0
  · by_cases ha1 : a1 = 0
    · -- `shift0 = false, shift1 = false, any_shift = false, elim = false`
      have hnz0 : decide (a0 ≠ 0) = false := by simp [ha0]
      have hnz1 : decide (a1 ≠ 0) = false := by simp [ha1]
      simp only [hnz0, hnz1, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      unfold KLTruncRefines; dsimp only
      refine ⟨rfl, rfl, hdeg_add 0 hV0s hV1s, hdeg_add 0 hN0s hN1s,
        fun a ha => hV1s a (by omega), fun b hb => hN1s b (by omega), ?_, ?_, ?_⟩
      · intro j hj
        have huj := hu_eq j (by omega)
        rw [hP0_add0, huj.1, huj.2, zero_mul, IsField.add_zero]
        exact ⟨rfl, rfl⟩
      · intro hd0_le
        rw [hP0_add0, hP0_mask (s + 2) (s + 2) (by omega) (by omega) hd0_le]
        cases h : st.P0 with | mk V N => unfold klPairAddScale; congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
      · intro hd1_le
        exact hP1_mask (s + 1) (s + 1) (by omega) (by omega) hd1_le
    · -- `a0 = 0, a1 ≠ 0`: `shift0 = false, shift1 = true, any_shift = true, elim = false`
      have hnz0 : decide (a0 ≠ 0) = false := by simp [ha0]
      have hnz1 : decide (a1 ≠ 0) = true := by simp [ha1]
      simp only [hnz0, hnz1, Bool.false_and, Bool.true_and, Bool.not_false, Bool.true_or,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      unfold KLTruncRefines; dsimp only
      refine ⟨rfl, rfl, hdeg_add 0 hV0s hV1s, hdeg_add 0 hN0s hN1s,
        hdeg_step a1 hV1s, hdeg_step a1 hN1s, ?_, ?_, ?_⟩
      · intro j hj
        have huj := hu_eq j (by omega)
        rw [hP0_add0, klDiscrepancy_stepUpdate hV1 hN1, huj.1, huj.2, zero_mul, IsField.add_zero]
        exact ⟨rfl, rfl⟩
      · intro hd0_le
        rw [hP0_add0, hP0_mask (s + 2) (s + 2) (by omega) (by omega) hd0_le]
        cases h : st.P0 with | mk V N => unfold klPairAddScale; congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
      · intro hd1_le
        exact hP1_step_eq a1 hd1_le
  · by_cases ha1 : a1 = 0
    · -- `a0 ≠ 0, a1 = 0`: `shift0 = true, shift1 = false, any_shift = true, elim = false`
      have hnz0 : decide (a0 ≠ 0) = true := by simp [ha0]
      have hnz1 : decide (a1 ≠ 0) = false := by simp [ha1]
      simp only [hnz0, hnz1, Bool.false_and, Bool.true_and, Bool.not_false, Bool.true_or,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      unfold KLTruncRefines; dsimp only
      refine ⟨rfl, rfl, hdeg_step a0 hV0s, hdeg_step a0 hN0s,
        hdeg_add 0 hV1s hV0s, hdeg_add 0 hN1s hN0s, ?_, ?_, ?_⟩
      · intro j hj
        have huj := hu_eq j (by omega)
        rw [hP1_add0, klDiscrepancy_stepUpdate hV0 hN0, huj.1, huj.2, zero_mul, IsField.add_zero]
        exact ⟨rfl, rfl⟩
      · intro hd0_le
        exact hP0_step_eq a0 hd0_le
      · intro hd1_le
        rw [hP1_add0, hP1_mask (s + 2) (s + 2) (by omega) (by omega) hd1_le]
        cases h : st.P1 with | mk V N => unfold klPairAddScale; congr 1 <;> (funext k; rw [zero_mul, IsField.add_zero])
    · -- `a0 ≠ 0, a1 ≠ 0`: `elim = true`!
      by_cases hdle : st.d0 ≤ st.d1
      · -- `shift0 = true, shift1 = false, elim = true`
        have hnz0 : decide (a0 ≠ 0) = true := by simp [ha0]
        have hnz1 : decide (a1 ≠ 0) = true := by simp [ha1]
        have hd : decide (st.d0 ≤ st.d1) = true := by simp [hdle]
        simp only [hnz0, hnz1, hd, Bool.not_true, Bool.false_or, Bool.true_and, Bool.and_false,
          Bool.true_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        unfold KLTruncRefines; dsimp only
        refine ⟨rfl, rfl, hdeg_step a0 hV0s, hdeg_step a0 hN0s,
          hdeg_add (a1 * a0⁻¹) hV1s hV0s, hdeg_add (a1 * a0⁻¹) hN1s hN0s, ?_, ?_, ?_⟩
        · intro j hj
          have huj := hu_eq j (by omega)
          rw [klDiscrepancy_stepUpdate hV0 hN0, klDiscrepancy_addScale hV1 hN1 hV0 hN0 hdle, huj.1, huj.2]
          exact ⟨rfl, rfl⟩
        · intro hd0_le
          exact hP0_step_eq a0 hd0_le
        · intro hd1_le
          rw [hP1_mask (s + 2) (s + 2) (by omega) (by omega) hd1_le,
              hP0_mask (s + 1) (s + 1) (by omega) (by omega) (by omega)]
      · -- `d1 < d0`: `shift0 = false, shift1 = true, elim = true`
        have hnz0 : decide (a0 ≠ 0) = true := by simp [ha0]
        have hnz1 : decide (a1 ≠ 0) = true := by simp [ha1]
        have hd : decide (st.d0 ≤ st.d1) = false := by simp [hdle]
        simp only [hnz0, hnz1, hd, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_true,
          Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        unfold KLTruncRefines; dsimp only
        refine ⟨rfl, rfl, hdeg_add (a0 * a1⁻¹) hV0s hV1s, hdeg_add (a0 * a1⁻¹) hN0s hN1s,
          hdeg_step a1 hV1s, hdeg_step a1 hN1s, ?_, ?_, ?_⟩
        · intro j hj
          have huj := hu_eq j (by omega)
          rw [klDiscrepancy_addScale hV0 hN0 hV1 hN1 (by omega), klDiscrepancy_stepUpdate hV1 hN1, huj.1, huj.2]
          exact ⟨rfl, rfl⟩
        · intro hd0_le
          rw [hP0_mask (s + 2) (s + 2) (by omega) (by omega) hd0_le,
              hP1_mask (s + 1) (s + 1) (by omega) (by omega) (by omega)]
        · intro hd1_le
          exact hP1_step_eq a1 hd1_le

theorem klTruncRun_refines_klRun {N : Nat} (g r : Fin N → F) {K t : Nat} (hK : 1 ≤ K) :
    ∀ (s : Nat) (hs : s ≤ N),
      KLTruncRefines g r K t s (klRun g r K s hs) (klTruncRun g r K t s hs)
  | 0, _ => by
      unfold klRun klTruncRun klInit klTruncInit KLTruncRefines
      dsimp only
      refine ⟨rfl, rfl, fun _ _ => rfl, ?_, ?_, fun _ _ => rfl, ?_, fun _ => rfl, fun _ => rfl⟩
      · intro k hk; dsimp only; rw [ite_neg' (by omega)]
      · intro k hk; dsimp only; rw [ite_neg' (by omega)]
      · intro j _
        unfold klDiscrepancy
        have hV0_0 : linEval (fun _ : Nat => (0 : F)) 0 (r j) = 0 := linEval_zero_poly 0 (r j)
        have hN0_0 : linEval (fun k => if k = 0 then (1 : F) else 0) 0 (g j) = g j := by
          simp [linEval, IsField.one_mul]
        have hN1_0 : linEval (fun _ : Nat => (0 : F)) (K - 1) (g j) = 0 := linEval_zero_poly (K - 1) (g j)
        have hV1_0 : linEval (fun k => if k = 0 then (1 : F) else 0) (K - 1) (r j) = r j := by
          rw [linEval_eq_of_degLe (d := 0) (fun k hk => by rw [ite_neg' (by omega)]) (Nat.zero_le _)]
          simp [linEval, IsField.one_mul]
        rw [hV0_0, hN0_0, hN1_0, hV1_0, IsField.zero_add, IsField.add_zero]
        exact ⟨rfl, rfl⟩
  | s + 1, hs =>
      klTruncStep_refines g r hK s (by omega)
        (kl_run_invariant g r K s (by omega))
        (klTruncRun_refines_klRun g r hK s (by omega))

/-- **Theorem (Zero-Truncation Bit-Sliced Loop Equivalence — `gabidulin_bitsliced_ct.rs:595-745`):**
    The finite-window (`v_len = t + 1, n_len = K + t`) + incrementally-updated `u`-slot decoder
    `klTruncDecode` computes the **EXACT SAME** winning generator `(V_win, N_win)` and the **EXACT SAME**
    decoded message `M̂ = M` as the unbounded mathematical Kötter–Loidreau decoder `klDecode`! -/
theorem klTruncRun_win_eq_klRun_win {N K : Nat} (hK : 1 ≤ K) (hKN : K ≤ N) (g r : Fin N → F) :
    let t := (N - K) / 2
    let rUsed := K + 2 * t;
    klTruncSelectWin (klTruncRun g r K t rUsed (by omega)) =
      klSelectWin (klRun g r K rUsed (by omega)) ∧
    ∀ m idx, klTruncDecode m K g r idx = klDecode m K g r idx := by
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  have hrle : rUsed ≤ N := by omega
  have hinv := kl_run_invariant g r K rUsed hrle
  have href := klTruncRun_refines_klRun g r (t := t) hK rUsed hrle
  rcases hinv with ⟨_, _, hsum, _⟩
  rcases href with ⟨hd0, hd1, _, _, _, _, _, hP0_eq, hP1_eq⟩
  have hwin : klTruncSelectWin (klTruncRun g r K t rUsed hrle) = klSelectWin (klRun g r K rUsed hrle) := by
    unfold klTruncSelectWin klSelectWin
    rw [hd0, hd1]
    by_cases hle : (klRun g r K rUsed hrle).d0 ≤ (klRun g r K rUsed hrle).d1
    · simp only [hle, ↓reduceIte]
      exact hP0_eq (by omega)
    · simp only [hle, ↓reduceIte]
      exact hP1_eq (by omega)
  refine ⟨hwin, ?_⟩
  intro m idx
  dsimp only [klTruncDecode, klDecode]
  have hrle' : K + 2 * ((N - K) / 2) ≤ N := hrle
  simp only [hrle', ↓reduceDIte]
  change oreQDivBacksub m K t (frobNormalize t t (klTruncSelectWin (klTruncRun g r K t rUsed hrle))).V
      (frobNormalize t t (klTruncSelectWin (klTruncRun g r K t rUsed hrle))).N idx =
    oreQDivBacksub m K t (frobNormalize t t (klSelectWin (klRun g r K rUsed hrle))).V
      (frobNormalize t t (klSelectWin (klRun g r K rUsed hrle))).N idx
  rw [hwin]

end OreAlgebra

end InkPoolProofs.Bridge4GabidulinDecoder

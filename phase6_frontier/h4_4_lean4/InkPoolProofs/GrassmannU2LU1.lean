/-!
# Analytic Grassmannian Distance & Exact Coordinate Bias of `U_2 L U_1`

Formalization (Mathlib-free Lean 4.36.0) of the Grassmannian distribution
`D_d` induced by taking the `d`-dimensional row span of the top `d` rows of
`U_2 * L * U_1` over `F_2^m`, where `U_2, U_1 in UT_+(m)` are unit upper
triangular and `L in LT_+(m)` is unit lower triangular:
1. Unconditional full rank `rk(topRows d (U_2 * L * U_1)) = d` (`d <= m`).
2. Analytic TV-distance upper bound against the uniform Grassmannian `U_d`:
   `Delta(D_d, U_d) <= 1 - prod_{i=0}^{d-1} (1 - 2^{i-(m-d)}) <= (2^d - 1) / 2^{m-d} < 2^{2d-m}`
   for `1 <= d`, `2 * d <= m`.
3. Exact first-coordinate bias:
   `Pr[e_0 in F] = (2^d - 1) / 2^m + 2^{d - 2m} > (2^d - 1) / (2^m - 1)`
   for `1 <= d <= m` (strictly greater whenever `2 <= d <= m`).
4. Exhaustive bitmask verification for `m = 4, d = 2` (`|Gr(2,4)| = 35`,
   `Pr[1 in F] = 13/64`, exact `TV = 61/2240 <= 5/8`) and `m = 173` production
   parameter certificates for `d in {9, 8, 11}`.

No `sorry`, no custom axioms, no `native_decide`, Mathlib-free Lean 4.36.0.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace InkPoolProofs.GrassmannU2LU1

/-! ## Section 1: Finite List Counting & Total Variation Helpers -/

private def sumList {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumList rest f

private theorem sumList_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumList xs (fun x => f x + g x) = sumList xs f + sumList xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [sumList, ih]; omega

private theorem sumList_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumList (xs ++ ys) f = sumList xs f + sumList ys f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [List.cons_append, sumList, ih, Nat.add_assoc]

private theorem sumList_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumList (xs.map g) f = sumList xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, sumList, ih]

private theorem sumList_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    sumList xs (fun x => c * f x) = c * sumList xs f := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList, ih, Nat.mul_add]

private theorem sumList_mul_right {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    sumList xs (fun x => f x * c) = sumList xs f * c := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList, ih, Nat.add_mul]

private theorem sumList_const {α : Type} (c : Nat) (xs : List α) :
    sumList xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp only [sumList, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem sumList_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [sumList]
      rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem sumList_le_sumList {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumList xs f ≤ sumList xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
      simp only [sumList]
      exact Nat.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem sumList_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumList xs (fun x => sumList ys (f x)) = sumList ys (fun y => sumList xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumList, sumList_const]
  | cons x rest ih => simp only [sumList, ih, ← sumList_add]

private theorem sumList_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    sumList (xs.flatMap g) f = sumList xs (fun x => sumList (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

private theorem sumList_pair {α β : Type} (xs : List α) (ys : List β) (f : α × β → Nat) :
    sumList (xs.flatMap (fun x => ys.map (fun y => (x, y)))) f =
    sumList xs (fun x => sumList ys (fun y => f (x, y))) := by
  rw [sumList_flatMap]
  apply sumList_congr; intro x _
  rw [sumList_map]

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [hk x (.head _), ih (fun y hy => hk y (.tail _ hy))]
      omega

private theorem sumList_filter_split {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    sumList xs f = sumList (xs.filter p) f + sumList (xs.filter (fun x => !p x)) f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [sumList, List.filter]
      cases hp : p x <;> simp only [Bool.not_false, Bool.not_true, sumList] <;> omega

private theorem length_filter_split {α : Type} (xs : List α) (p : α → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !p x)).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.length_cons, List.filter]
      cases hp : p x <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega

private theorem sumList_filter_eq_sumList_ite {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    sumList (xs.filter p) f = sumList xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.filter, sumList]
      cases hp : p x <;> simp only [↓reduceIte, Bool.false_eq_true, sumList, ih] <;> omega

private theorem nodup_map_inj {α β : Type} (f : α → β) {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
      rintro ⟨y, hy, hxy⟩
      have heq := hinj y (.tail _ hy) x (.head _) hxy
      subst heq
      exact hnd.1 hy

private theorem nodup_append_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ z, z ∈ l1 → z ∈ l2 → False) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a rest ih =>
      rw [List.nodup_cons] at h1
      simp only [List.cons_append, List.nodup_cons, List.mem_append]
      refine ⟨fun h => ?_, ih h1.2 (fun z hz => hd z (.tail _ hz))⟩
      rcases h with ha | ha
      · exact h1.1 ha
      · exact hd a (.head _) ha

private theorem nodup_flatMap_disj {α β : Type} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup)
    (hnd : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at hxs
      simp only [List.flatMap_cons]
      apply nodup_append_disj (hnd x (.head _))
      · exact ih hxs.2 (fun y hy => hnd y (.tail _ hy))
          (fun a ha b hb => hdisj a (.tail _ ha) b (.tail _ hb))
      · intro z hzx hzrest
        rw [List.mem_flatMap] at hzrest
        rcases hzrest with ⟨y, hy, hzy⟩
        have hne : x ≠ y := fun h => hxs.1 (h ▸ hy)
        exact hdisj x (.head _) y (.tail _ hy) hne z hzx hzy

private theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at h
      simp only [List.filter]
      cases hp : p x
      · exact ih h.2
      · rw [List.nodup_cons]
        exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private def eraseDec {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: rest => if x = a then rest else x :: eraseDec a rest

private theorem mem_eraseDec_of_ne {α : Type} [DecidableEq α] {x a : α} {ys : List α}
    (hne : x ≠ a) (hx : x ∈ ys) : x ∈ eraseDec a ys := by
  induction ys with
  | nil => cases hx
  | cons y rest ih =>
      simp only [eraseDec]
      by_cases hy : y = a
      · subst hy
        simp only [↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hne
        · exact h
      · simp only [hy, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.mp hx with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (ih h)

private theorem mem_of_mem_eraseDec {α : Type} [DecidableEq α] {x a : α} {ys : List α}
    (hx : x ∈ eraseDec a ys) : x ∈ ys := by
  induction ys with
  | nil => cases hx
  | cons y rest ih =>
      simp only [eraseDec] at hx
      by_cases hy : y = a
      · simp only [hy, ↓reduceIte] at hx
        exact .tail _ hx
      · simp only [hy, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | h
        · exact .head _
        · exact .tail _ (ih h)

private theorem nodup_eraseDec {α : Type} [DecidableEq α] (a : α) {ys : List α}
    (hnd : ys.Nodup) : (eraseDec a ys).Nodup := by
  induction ys with
  | nil => simp [eraseDec]
  | cons y rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [eraseDec]
      by_cases hy : y = a
      · simp only [hy, ↓reduceIte]; exact hnd.2
      · simp only [hy, ↓reduceIte, List.nodup_cons]
        exact ⟨fun h => hnd.1 (mem_of_mem_eraseDec h), ih hnd.2⟩

private theorem sumList_eraseDec {α : Type} [DecidableEq α] (a : α) (ys : List α) (f : α → Nat)
    (ha : a ∈ ys) : sumList ys f = f a + sumList (eraseDec a ys) f := by
  induction ys with
  | nil => cases ha
  | cons y rest ih =>
      simp only [eraseDec]
      by_cases hy : y = a
      · subst hy; simp only [↓reduceIte, sumList]
      · have ha' : a ∈ rest := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact absurd rfl hy
          · exact h
        simp only [hy, ↓reduceIte, sumList, ih ha']
        omega

private theorem mem_of_mem_eraseDec_ne {α : Type} [DecidableEq α] {x a : α} {ys : List α}
    (hnd : ys.Nodup) (hx : x ∈ eraseDec a ys) : x ≠ a := by
  induction ys with
  | nil => cases hx
  | cons y rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [eraseDec] at hx
      by_cases hy : y = a
      · subst hy; simp only [↓reduceIte] at hx
        intro heq; subst heq; exact hnd.1 hx
      · simp only [hy, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | h
        · exact hy
        · exact ih hnd.2 h

private theorem sumList_eq_of_nodup_equiv {α : Type} [DecidableEq α]
    (xs ys : List α) (f : α → Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) (heq : ∀ x, x ∈ xs ↔ x ∈ ys) :
    sumList xs f = sumList ys f := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons b _ => exact absurd ((heq b).mpr (.head _)) (by simp)
  | cons a rest ih =>
      rw [List.nodup_cons] at hx
      have ha : a ∈ ys := (heq a).mp (.head _)
      rw [sumList, sumList_eraseDec a ys f ha]
      congr 1
      apply ih (eraseDec a ys) hx.2 (nodup_eraseDec a hy)
      intro x
      constructor
      · intro hxr
        have hne : x ≠ a := fun h => hx.1 (h ▸ hxr)
        exact mem_eraseDec_of_ne hne ((heq x).mp (.tail _ hxr))
      · intro hxy
        have hne : x ≠ a := mem_of_mem_eraseDec_ne hy hxy
        have hxm : x ∈ ys := mem_of_mem_eraseDec hxy
        rcases List.mem_cons.mp ((heq x).mpr hxm) with rfl | hr
        · exact absurd rfl hne
        · exact hr

private theorem sumList_bij {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (f : α → β) (g : β → Nat)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ ys)
    (hsurj : ∀ y ∈ ys, ∃ x ∈ xs, f x = y)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) :
    sumList xs (fun x => g (f x)) = sumList ys g := by
  rw [← sumList_map xs f g]
  apply sumList_eq_of_nodup_equiv (xs.map f) ys g (nodup_map_inj f hxs hinj) hys
  intro y
  simp only [List.mem_map]
  exact ⟨fun ⟨x, hx, he⟩ => he ▸ hmap x hx, hsurj y⟩

private theorem length_bij {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (f : α → β)
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ ys)
    (hsurj : ∀ y ∈ ys, ∃ x ∈ xs, f x = y)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) :
    xs.length = ys.length := by
  have h := sumList_bij xs ys f (fun _ => 1) hxs hys hmap hsurj hinj
  simpa [sumList_const] using h

private theorem pigeonhole_bij_endo {α : Type} [DecidableEq α]
    (xs : List α) (f : α → α)
    (hxs : xs.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ xs)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) :
    ∀ y ∈ xs, ∃ x ∈ xs, f x = y := by
  have hsub : ∀ (xs ys : List α), xs.Nodup → ys.Nodup → (∀ y ∈ ys, y ∈ xs) → ys.length ≤ xs.length := by
    intro xs' ys' hxs' hys' hmem
    induction ys' generalizing xs' with
    | nil => exact Nat.zero_le _
    | cons a rest ih =>
        rw [List.nodup_cons] at hys'
        have ha : a ∈ xs' := hmem a (.head _)
        have hlen : xs'.length = 1 + (eraseDec a xs').length := by
          have hs := sumList_eraseDec a xs' (fun _ => 1) ha
          simpa [sumList_const] using hs
        have hle := ih (eraseDec a xs') (nodup_eraseDec a hxs') hys'.2 fun y hy =>
          mem_eraseDec_of_ne (fun h => hys'.1 (h ▸ hy)) (hmem y (.tail _ hy))
        simp only [List.length_cons]
        omega
  intro y hy
  by_cases hmem : y ∈ xs.map f
  · exact List.mem_map.mp hmem
  · exfalso
    have hnd : (y :: xs.map f).Nodup := by
      rw [List.nodup_cons]
      exact ⟨hmem, nodup_map_inj f hxs hinj⟩
    have hsubm : ∀ z ∈ (y :: xs.map f), z ∈ xs := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hy
      · rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
        exact hmap x hx
    have hle := hsub xs (y :: xs.map f) hxs hnd hsubm
    simp only [List.length_cons, List.length_map] at hle
    omega

private def natAbsDiff (a b : Nat) : Nat := (a - b) + (b - a)

private theorem natAbsDiff_symm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; omega

private theorem natAbsDiff_min (a b : Nat) :
    natAbsDiff a b + 2 * min a b = a + b := by
  unfold natAbsDiff
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

private theorem natAbsDiff_add_le (a1 b1 a2 b2 : Nat) :
    natAbsDiff (a1 + a2) (b1 + b2) ≤ natAbsDiff a1 b1 + natAbsDiff a2 b2 := by
  unfold natAbsDiff; omega

private theorem natAbsDiff_sumList_le {γ : Type} (us : List γ) (f g : γ → Nat) :
    natAbsDiff (sumList us f) (sumList us g) ≤ sumList us (fun u => natAbsDiff (f u) (g u)) := by
  induction us with
  | nil => simp [sumList, natAbsDiff]
  | cons u rest ih =>
      simp only [sumList]
      exact Nat.le_trans (natAbsDiff_add_le _ _ _ _) (Nat.add_le_add_left ih _)

private def tvSum {α : Type} (xs : List α) (p q : α → Nat) (WP WQ : Nat) : Nat :=
  sumList xs (fun x => natAbsDiff (p x * WQ) (q x * WP))

private theorem tvSum_symm {α : Type} (xs : List α) (p q : α → Nat) (WP WQ : Nat) :
    tvSum xs p q WP WQ = tvSum xs q p WQ WP := by
  apply sumList_congr; intro x _; exact natAbsDiff_symm _ _

private theorem tvSum_bij {α : Type} [DecidableEq α] (xs : List α) (f : α → α)
    (p q : α → Nat) (WP WQ : Nat)
    (hxs : xs.Nodup) (hmap : ∀ x ∈ xs, f x ∈ xs)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) :
    tvSum xs (fun x => p (f x)) (fun x => q (f x)) WP WQ = tvSum xs p q WP WQ := by
  have hsurj := pigeonhole_bij_endo xs f hxs hmap hinj
  exact sumList_bij xs xs f (fun y => natAbsDiff (p y * WQ) (q y * WP)) hxs hxs hmap hsurj hinj

private theorem tvSum_avg_le {α γ : Type} (xs : List α) (us : List γ)
    (pu : γ → α → Nat) (q : α → Nat) (W1 WQ : Nat) :
    tvSum xs (fun x => sumList us (fun u => pu u x)) q (us.length * W1) WQ ≤
    sumList us (fun u => tvSum xs (pu u) q W1 WQ) := by
  unfold tvSum
  rw [sumList_swap]
  apply sumList_le_sumList; intro x _
  have hmul : sumList us (fun u => pu u x) * WQ = sumList us (fun u => pu u x * WQ) := by
    rw [sumList_mul_right]
  have hconst : q x * (us.length * W1) = sumList us (fun _ => q x * W1) := by
    rw [sumList_const]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hmul, hconst]
  exact natAbsDiff_sumList_le us (fun u => pu u x * WQ) (fun _ => q x * W1)

private theorem tvSum_le_of_good {α : Type} (xs : List α) (p : α → Nat) (WP : Nat)
    (hsum : sumList xs p = WP)
    (good : α → Bool) (low : Nat)
    (hlow : ∀ x ∈ xs, good x = true → low ≤ p x)
    (hle : low * xs.length ≤ WP) :
    tvSum xs p (fun _ => 1) WP xs.length ≤
    2 * xs.length * (WP - (xs.filter good).length * low) := by
  have htot : tvSum xs p (fun _ => 1) WP xs.length +
      2 * sumList xs (fun x => min (p x * xs.length) WP) = 2 * WP * xs.length := by
    unfold tvSum
    rw [← sumList_mul_left 2 xs (fun x => min (p x * xs.length) WP)]
    rw [← sumList_add]
    have hcongr : sumList xs (fun x => natAbsDiff (p x * xs.length) (1 * WP) +
        2 * min (p x * xs.length) WP) = sumList xs (fun x => p x * xs.length + WP) := by
      apply sumList_congr; intro x _
      simpa [Nat.one_mul] using natAbsDiff_min (p x * xs.length) WP
    rw [hcongr, sumList_add, sumList_mul_right, hsum, sumList_const]
    have hmc : xs.length * WP = WP * xs.length := Nat.mul_comm _ _
    have hmc2 : 2 * WP * xs.length = 2 * (WP * xs.length) := Nat.mul_assoc _ _ _
    rw [hmc, hmc2]
    omega
  have hsplit : sumList (xs.filter good) (fun x => min (p x * xs.length) WP) ≤
      sumList xs (fun x => min (p x * xs.length) WP) := by
    rw [sumList_filter_split xs good]; exact Nat.le_add_right _ _
  have hgood : (xs.filter good).length * (low * xs.length) ≤
      sumList (xs.filter good) (fun x => min (p x * xs.length) WP) := by
    rw [← sumList_const (low * xs.length) (xs.filter good)]
    apply sumList_le_sumList; intro x hx
    have hmem := (List.mem_filter.mp hx).1
    have hgd := (List.mem_filter.mp hx).2
    have hpx := Nat.mul_le_mul_right xs.length (hlow x hmem hgd)
    exact Nat.le_min.mpr ⟨hpx, hle⟩
  have hgcount_le : (xs.filter good).length * low ≤ WP := by
    have hsub := Nat.le_trans hgood hsplit
    have hs2 : sumList xs (fun x => min (p x * xs.length) WP) ≤ WP * xs.length := by
      calc sumList xs (fun x => min (p x * xs.length) WP)
        _ ≤ sumList xs (fun _ => WP) := sumList_le_sumList _ _ _ (fun _ _ => Nat.min_le_right _ _)
        _ = xs.length * WP := sumList_const WP xs
        _ = WP * xs.length := Nat.mul_comm _ _
    have hmul : (xs.filter good).length * low * xs.length ≤ WP * xs.length := by
      have : (xs.filter good).length * low * xs.length = (xs.filter good).length * (low * xs.length) :=
        Nat.mul_assoc _ _ _
      rw [this]
      exact Nat.le_trans hsub hs2
    by_cases hx0 : xs.length = 0
    · have : (xs.filter good).length = 0 := by
        have := length_filter_split xs good; omega
      simp [this]
    · exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hx0)
  have hmin_ge : 2 * ((xs.filter good).length * low) * xs.length ≤
      2 * sumList xs (fun x => min (p x * xs.length) WP) := by
    have : 2 * ((xs.filter good).length * low) * xs.length =
        2 * ((xs.filter good).length * (low * xs.length)) := by
      simp only [Nat.mul_assoc]
    rw [this]
    exact Nat.mul_le_mul_left 2 (Nat.le_trans hgood hsplit)
  have hrhs : 2 * xs.length * (WP - (xs.filter good).length * low) =
      2 * WP * xs.length - 2 * ((xs.filter good).length * low) * xs.length := by
    rw [Nat.mul_sub_left_distrib]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [hrhs]
  omega

/-! ## Section 2: `F_2` Linear Algebra, `FullRank`, Right Inverse & Enumeration -/

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem bool_false_xor (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem bool_and_xor_left (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private def foldXor : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (foldXor n f) (f n)

private theorem foldXor_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : foldXor n f = foldXor n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [foldXor, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem foldXor_false (n : Nat) : foldXor n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [foldXor, ih, bool_xor_false]

private theorem foldXor_xor (n : Nat) (f g : Nat → Bool) :
    foldXor n (fun i => xor (f i) (g i)) = xor (foldXor n f) (foldXor n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [foldXor, ih]
      rw [bool_xor_assoc, bool_xor_assoc]
      congr 1
      rw [← bool_xor_assoc, bool_xor_comm (foldXor n g) (f n), bool_xor_assoc]

private theorem foldXor_and_left (b : Bool) (n : Nat) (f : Nat → Bool) :
    (b && foldXor n f) = foldXor n (fun i => b && f i) := by
  induction n with
  | zero => simp [foldXor]
  | succ n ih => simp only [foldXor, bool_and_xor_left, ih]

private theorem foldXor_and_right (n : Nat) (f : Nat → Bool) (b : Bool) :
    (foldXor n f && b) = foldXor n (fun i => f i && b) := by
  induction n with
  | zero => simp [foldXor]
  | succ n ih => simp only [foldXor, bool_and_xor_right, ih]

private theorem foldXor_swap (a b : Nat) (f : Nat → Nat → Bool) :
    foldXor a (fun i => foldXor b (fun j => f i j)) =
    foldXor b (fun j => foldXor a (fun i => f i j)) := by
  induction a with
  | zero => simp [foldXor, foldXor_false]
  | succ a ih => simp only [foldXor, ih, foldXor_xor]

private theorem foldXor_single : ∀ (n k : Nat) (b : Bool),
    k < n → foldXor n (fun i => if i = k then b else false) = b
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, b, hk => by
      simp only [foldXor]
      by_cases hkn : k = n
      · subst hkn
        have hz : foldXor k (fun i => if i = k then b else false) = false := by
          rw [foldXor_congr (g := fun _ => false) (fun i hi => by
            have hne : i ≠ k := by omega
            simp [hne])]
          exact foldXor_false k
        simp only [hz, ↓reduceIte, bool_false_xor]
      · have hkn' : n ≠ k := fun h => hkn h.symm
        simp only [hkn', ↓reduceIte, bool_xor_false]
        exact foldXor_single n k b (by omega)

private theorem foldXor_add (a b : Nat) (f : Nat → Bool) :
    foldXor (a + b) f = xor (foldXor a f) (foldXor b (fun j => f (a + j))) := by
  induction b with
  | zero => simp [foldXor]
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 from Nat.add_assoc a b 1, foldXor, foldXor, ih, bool_xor_assoc]

private def checkFinAux (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && checkFinAux p n

private theorem checkFinAux_iff (p : Nat → Bool) :
    ∀ n, checkFinAux p n = true ↔ ∀ i, i < n → p i = true
  | 0 => ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
      simp only [checkFinAux, Bool.and_eq_true, checkFinAux_iff p n]
      constructor
      · intro ⟨hn, hlt⟩ i hi
        by_cases h : i = n
        · subst h; exact hn
        · exact hlt i (by omega)
      · intro h
        exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private instance instDecEqFinFun {n : Nat} {α : Type} [DecidableEq α] :
    DecidableEq (Fin n → α) := fun f g =>
  if h : checkFinAux (fun i => if hi : i < n then decide (f ⟨i, hi⟩ = g ⟨i, hi⟩) else true) n = true then
    isTrue (funext fun ⟨i, hi⟩ => by
      have hp := (checkFinAux_iff _ n).mp h i hi
      simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hp
      exact hp)
  else
    isFalse (fun hfg => h ((checkFinAux_iff _ n).mpr fun i hi => by
      simp only [hi, ↓reduceDIte, decide_eq_true_eq, hfg]))

abbrev Vec (n : Nat) := Fin n → Bool
abbrev Mat (r c : Nat) := Fin r → Fin c → Bool

def vecZero (n : Nat) : Vec n := fun _ => false
def vecAdd {n : Nat} (u v : Vec n) : Vec n := fun i => xor (u i) (v i)
def matZero (r c : Nat) : Mat r c := fun _ _ => false
def matAdd {r c : Nat} (A B : Mat r c) : Mat r c := fun i j => xor (A i j) (B i j)
def idMat (n : Nat) : Mat n n := fun i j => decide (i.val = j.val)
def basisVec (n : Nat) (k : Nat) : Vec n := fun i => decide (i.val = k)
def transpose {r c : Nat} (A : Mat r c) : Mat c r := fun j i => A i j

def vecDot {n : Nat} (u v : Vec n) : Bool :=
  foldXor n (fun i => if h : i < n then u ⟨i, h⟩ && v ⟨i, h⟩ else false)

def vecMulMat {r c : Nat} (x : Vec r) (A : Mat r c) : Vec c :=
  fun j => foldXor r (fun i => if h : i < r then x ⟨i, h⟩ && A ⟨i, h⟩ j else false)

def matMulVec {r c : Nat} (A : Mat r c) (x : Vec c) : Vec r :=
  fun i => foldXor c (fun j => if h : j < c then A i ⟨j, h⟩ && x ⟨j, h⟩ else false)

def matMul {r k c : Nat} (A : Mat r k) (B : Mat k c) : Mat r c :=
  fun i j => foldXor k (fun t => if h : t < k then A i ⟨t, h⟩ && B ⟨t, h⟩ j else false)

private theorem vecAdd_comm {n : Nat} (u v : Vec n) : vecAdd u v = vecAdd v u := by
  funext i; exact bool_xor_comm _ _

private theorem vecAdd_assoc {n : Nat} (u v w : Vec n) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; exact bool_xor_assoc _ _ _

private theorem vecAdd_self {n : Nat} (u : Vec n) : vecAdd u u = vecZero n := by
  funext i; exact bool_xor_self _

private theorem vecAdd_zero {n : Nat} (u : Vec n) : vecAdd u (vecZero n) = u := by
  funext i; exact bool_xor_false _

private theorem vecZero_add {n : Nat} (u : Vec n) : vecAdd (vecZero n) u = u := by
  funext i; exact bool_false_xor _

private theorem matAdd_self {r c : Nat} (A : Mat r c) : matAdd A A = matZero r c := by
  funext i j; exact bool_xor_self _

private theorem matAdd_zero {r c : Nat} (A : Mat r c) : matAdd A (matZero r c) = A := by
  funext i j; exact bool_xor_false _

private theorem matAdd_assoc {r c : Nat} (A B C : Mat r c) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact bool_xor_assoc _ _ _

private theorem matAdd_comm {r c : Nat} (A B : Mat r c) : matAdd A B = matAdd B A := by
  funext i j; exact bool_xor_comm _ _

private theorem vecDot_comm {n : Nat} (u v : Vec n) : vecDot u v = vecDot v u := by
  unfold vecDot
  apply foldXor_congr; intro i hi
  simp only [hi, ↓reduceDIte, Bool.and_comm]

private theorem vecDot_zero_left {n : Nat} (v : Vec n) : vecDot (vecZero n) v = false := by
  unfold vecDot vecZero
  rw [foldXor_congr (g := fun _ => false) (fun i hi => by simp [hi])]
  exact foldXor_false n

private theorem vecDot_zero_right {n : Nat} (u : Vec n) : vecDot u (vecZero n) = false := by
  rw [vecDot_comm]; exact vecDot_zero_left u

private theorem vecDot_add_left {n : Nat} (u1 u2 v : Vec n) :
    vecDot (vecAdd u1 u2) v = xor (vecDot u1 v) (vecDot u2 v) := by
  unfold vecDot vecAdd
  rw [← foldXor_xor]
  apply foldXor_congr; intro i hi
  simp only [hi, ↓reduceDIte, bool_and_xor_right]

private theorem vecDot_add_right {n : Nat} (u v1 v2 : Vec n) :
    vecDot u (vecAdd v1 v2) = xor (vecDot u v1) (vecDot u v2) := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm u v1, vecDot_comm u v2]

private theorem vecDot_basis_right {n : Nat} (u : Vec n) (k : Fin n) :
    vecDot u (basisVec n k.val) = u k := by
  unfold vecDot basisVec
  have hc : foldXor n (fun i => if h : i < n then u ⟨i, h⟩ && decide (i = k.val) else false) =
      foldXor n (fun i => if i = k.val then u k else false) := by
    apply foldXor_congr; intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases h : i = k.val
    · have hk : (⟨i, hi⟩ : Fin n) = k := Fin.ext h
      rw [hk]; simp [h]
    · simp [h]
  rw [hc, foldXor_single n k.val (u k) k.isLt]

private theorem vecDot_basis_left {n : Nat} (k : Fin n) (v : Vec n) :
    vecDot (basisVec n k.val) v = v k := by
  rw [vecDot_comm]; exact vecDot_basis_right v k

private theorem vecMulMat_zero_left {r c : Nat} (A : Mat r c) :
    vecMulMat (vecZero r) A = vecZero c := by
  funext j; unfold vecMulMat vecZero
  rw [foldXor_congr (g := fun _ => false) (fun i hi => by simp [hi])]
  exact foldXor_false r

private theorem vecMulMat_add_left {r c : Nat} (x y : Vec r) (A : Mat r c) :
    vecMulMat (vecAdd x y) A = vecAdd (vecMulMat x A) (vecMulMat y A) := by
  funext j; unfold vecMulMat vecAdd
  rw [← foldXor_xor]
  apply foldXor_congr; intro i hi; simp [hi, bool_and_xor_right]

private theorem vecMulMat_add_right {r c : Nat} (x : Vec r) (A B : Mat r c) :
    vecMulMat x (matAdd A B) = vecAdd (vecMulMat x A) (vecMulMat x B) := by
  funext j; unfold vecMulMat matAdd vecAdd
  rw [← foldXor_xor]
  apply foldXor_congr; intro i hi; simp [hi, bool_and_xor_left]

private theorem matMulVec_add_left {r c : Nat} (A B : Mat r c) (x : Vec c) :
    matMulVec (matAdd A B) x = vecAdd (matMulVec A x) (matMulVec B x) := by
  funext i; unfold matMulVec matAdd vecAdd
  rw [← foldXor_xor]
  apply foldXor_congr; intro j hj; simp [hj, bool_and_xor_right]

private theorem matMulVec_add_right {r c : Nat} (A : Mat r c) (x y : Vec c) :
    matMulVec A (vecAdd x y) = vecAdd (matMulVec A x) (matMulVec A y) := by
  funext i; unfold matMulVec vecAdd
  rw [← foldXor_xor]
  apply foldXor_congr; intro j hj; simp [hj, bool_and_xor_left]

private theorem matMulVec_zero {r c : Nat} (A : Mat r c) :
    matMulVec A (vecZero c) = vecZero r := by
  funext i; unfold matMulVec vecZero
  rw [foldXor_congr (g := fun _ => false) (fun j hj => by simp [hj])]
  exact foldXor_false c

private theorem vecDot_vecMulMat_eq_matMulVec {r c : Nat} (x : Vec r) (A : Mat r c) (y : Vec c) :
    vecDot (vecMulMat x A) y = vecDot x (matMulVec A y) := by
  unfold vecDot vecMulMat matMulVec
  have hL : foldXor c (fun j => if hj : j < c then foldXor r (fun i =>
      if hi : i < r then x ⟨i, hi⟩ && A ⟨i, hi⟩ ⟨j, hj⟩ else false) && y ⟨j, hj⟩ else false) =
      foldXor c (fun j => foldXor r (fun i =>
        if hi : i < r then if hj : j < c then x ⟨i, hi⟩ && A ⟨i, hi⟩ ⟨j, hj⟩ && y ⟨j, hj⟩ else false else false)) := by
    apply foldXor_congr; intro j hj
    simp only [hj, ↓reduceDIte, foldXor_and_right]
    apply foldXor_congr; intro i hi
    simp only [hi, ↓reduceDIte]
  have hR : foldXor r (fun i => if hi : i < r then x ⟨i, hi⟩ && foldXor c (fun j =>
      if hj : j < c then A ⟨i, hi⟩ ⟨j, hj⟩ && y ⟨j, hj⟩ else false) else false) =
      foldXor r (fun i => foldXor c (fun j =>
        if hi : i < r then if hj : j < c then x ⟨i, hi⟩ && A ⟨i, hi⟩ ⟨j, hj⟩ && y ⟨j, hj⟩ else false else false)) := by
    apply foldXor_congr; intro i hi
    simp only [hi, ↓reduceDIte, foldXor_and_left]
    apply foldXor_congr; intro j hj
    simp only [hj, ↓reduceDIte, Bool.and_assoc]
  rw [hL, hR, foldXor_swap]

private theorem vecMulMat_assoc {r k c : Nat} (x : Vec r) (A : Mat r k) (B : Mat k c) :
    vecMulMat (vecMulMat x A) B = vecMulMat x (matMul A B) := by
  funext j
  change vecDot (vecMulMat x A) (fun t => B t j) = vecDot x (matMulVec A (fun t => B t j))
  exact vecDot_vecMulMat_eq_matMulVec x A (fun t => B t j)

private theorem matMulVec_assoc {r k c : Nat} (A : Mat r k) (B : Mat k c) (x : Vec c) :
    matMulVec (matMul A B) x = matMulVec A (matMulVec B x) := by
  funext i
  change vecDot (vecMulMat (A i) B) x = vecDot (A i) (matMulVec B x)
  exact vecDot_vecMulMat_eq_matMulVec (A i) B x

private theorem matMul_assoc {r k s c : Nat} (A : Mat r k) (B : Mat k s) (C : Mat s c) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  change vecDot (vecMulMat (A i) B) (fun t => C t j) = vecDot (A i) (matMulVec B (fun t => C t j))
  exact vecDot_vecMulMat_eq_matMulVec (A i) B (fun t => C t j)

private theorem matMul_add_left {r k c : Nat} (A B : Mat r k) (C : Mat k c) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; exact vecDot_add_left (A i) (B i) (fun t => C t j)

private theorem matMul_add_right {r k c : Nat} (A : Mat r k) (B C : Mat k c) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; exact vecDot_add_right (A i) (fun t => B t j) (fun t => C t j)

private theorem vecMulMat_id {n : Nat} (x : Vec n) : vecMulMat x (idMat n) = x := by
  funext j
  change vecDot x (basisVec n j.val) = x j
  exact vecDot_basis_right x j

private theorem matMulVec_id {n : Nat} (x : Vec n) : matMulVec (idMat n) x = x := by
  funext i
  have hid : idMat n i = basisVec n i.val := funext fun j => by simp [idMat, basisVec, eq_comm]
  change vecDot (idMat n i) x = x i
  rw [hid]
  exact vecDot_basis_left i x

private theorem matMul_id_left {r c : Nat} (A : Mat r c) : matMul (idMat r) A = A := by
  funext i j
  have hid : idMat r i = basisVec r i.val := funext fun k => by simp [idMat, basisVec, eq_comm]
  change vecDot (idMat r i) (fun t => A t j) = A i j
  rw [hid]
  exact vecDot_basis_left i (fun t => A t j)

private theorem matMul_id_right {r c : Nat} (A : Mat r c) : matMul A (idMat c) = A := by
  funext i j; exact vecDot_basis_right (A i) j

private theorem transpose_transpose {r c : Nat} (A : Mat r c) :
    transpose (transpose A) = A := rfl

private theorem transpose_id (n : Nat) : transpose (idMat n) = idMat n := by
  funext i j; simp only [transpose, idMat, eq_comm]

private theorem transpose_mul {r k c : Nat} (A : Mat r k) (B : Mat k c) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext j i
  change vecDot (A i) (fun t => B t j) = vecDot (fun t => B t j) (A i)
  exact vecDot_comm _ _

private theorem vecMulMat_basis {r c : Nat} (k : Fin r) (A : Mat r c) :
    vecMulMat (basisVec r k.val) A = A k := by
  funext j; exact vecDot_basis_left k (fun t => A t j)

private theorem matMulVec_basis {r c : Nat} (A : Mat r c) (k : Fin c) :
    matMulVec A (basisVec c k.val) = fun i => A i k := by
  funext i; exact vecDot_basis_right (A i) k

private theorem exists_ne_zero_of_vec_ne {n : Nat} {w : Vec n} (hw : w ≠ vecZero n) :
    ∃ j : Fin n, w j = true := by
  by_cases h : checkFinAux (fun i => if hi : i < n then !w ⟨i, hi⟩ else true) n = true
  · exfalso
    apply hw
    funext ⟨i, hi⟩
    have hp := (checkFinAux_iff _ n).mp h i hi
    simp only [hi, ↓reduceDIte, Bool.not_eq_true'] at hp
    exact hp
  · have haux : ∀ m : Nat, ¬ (checkFinAux (fun i => if hi : i < n then !w ⟨i, hi⟩ else true) m = true) →
        ∃ j : Fin n, j.val < m ∧ w j = true := by
      intro m
      induction m with
      | zero => intro hz; exact absurd rfl hz
      | succ m ih =>
          intro hm
          simp only [checkFinAux, Bool.and_eq_true] at hm
          by_cases hlast : (if hi : m < n then !w ⟨m, hi⟩ else true) = true
          · have hprev : ¬ (checkFinAux (fun i => if hi : i < n then !w ⟨i, hi⟩ else true) m = true) :=
              fun h2 => hm ⟨hlast, h2⟩
            rcases ih hprev with ⟨j, hjm, hwj⟩
            exact ⟨j, Nat.lt_succ_of_lt hjm, hwj⟩
          · by_cases hmn : m < n
            · simp only [hmn, ↓reduceDIte, Bool.not_eq_true'] at hlast
              cases hwn : w ⟨m, hmn⟩
              · exact absurd hwn hlast
              · exact ⟨⟨m, hmn⟩, Nat.lt_succ_self m, hwn⟩
            · simp only [hmn, ↓reduceDIte] at hlast
              simp at hlast
    rcases haux n h with ⟨j, _, hwj⟩
    exact ⟨j, hwj⟩

def FullRank {r c : Nat} (A : Mat r c) : Prop :=
  ∀ x : Vec r, vecMulMat x A = vecZero c → x = vecZero r

def InRowSpan {r c : Nat} (A : Mat r c) (v : Vec c) : Prop :=
  ∃ x : Vec r, vecMulMat x A = v

def SameRowSpan {r1 r2 c : Nat} (A : Mat r1 c) (B : Mat r2 c) : Prop :=
  ∀ v : Vec c, InRowSpan A v ↔ InRowSpan B v

private theorem fullRank_right_inv : ∀ (d n : Nat) (A : Mat d n),
    FullRank A → ∃ R : Mat n d, matMul A R = idMat d
  | 0, _, _, _ => ⟨fun _ i => absurd i.isLt (Nat.not_lt_zero _),
      funext fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | d + 1, n, A, hA => by
      let A' : Mat d n := fun i j => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j
      let aLast : Vec n := A ⟨d, Nat.lt_succ_self d⟩
      have hA' : FullRank A' := by
        intro c' hc'
        let c : Vec (d + 1) := fun i => if hi : i.val < d then c' ⟨i.val, hi⟩ else false
        have hvc : vecMulMat c A = vecZero n := by
          funext j
          have hd : foldXor (d + 1) (fun i => if hi : i < d + 1 then c ⟨i, hi⟩ && A ⟨i, hi⟩ j else false) =
              xor (vecMulMat c' A' j) false := by
            simp only [foldXor]
            have h0 : c ⟨d, Nat.lt_succ_self d⟩ = false := by simp [c]
            simp only [Nat.lt_succ_self d, ↓reduceDIte, h0, Bool.false_and]
            congr 1
            apply foldXor_congr; intro i hi
            simp only [hi, Nat.lt_succ_of_lt hi, ↓reduceDIte, c, A']
          change foldXor (d + 1) _ = false
          rw [hd, bool_xor_false]
          exact congrFun hc' j
        have hc0 := hA c hvc
        funext ⟨i, hi⟩
        have hci := congrFun hc0 ⟨i, Nat.lt_succ_of_lt hi⟩
        simpa [c, hi, vecZero] using hci
      rcases fullRank_right_inv d n A' hA' with ⟨R', hAR'⟩
      let q : Vec d := vecMulMat aLast R'
      let w : Vec n := vecAdd aLast (vecMulMat q A')
      have hw : w ≠ vecZero n := by
        intro hw0
        let c : Vec (d + 1) := fun i => if hi : i.val < d then q ⟨i.val, hi⟩ else true
        have hvc : vecMulMat c A = vecZero n := by
          funext j
          have hd : foldXor (d + 1) (fun i => if hi : i < d + 1 then c ⟨i, hi⟩ && A ⟨i, hi⟩ j else false) =
              xor (vecMulMat q A' j) (aLast j) := by
            simp only [foldXor]
            have h0 : c ⟨d, Nat.lt_succ_self d⟩ = true := by simp [c]
            simp only [Nat.lt_succ_self d, ↓reduceDIte, h0, Bool.true_and]
            congr 1
            apply foldXor_congr; intro i hi
            simp only [hi, Nat.lt_succ_of_lt hi, ↓reduceDIte, c, A']
          change foldXor (d + 1) _ = false
          rw [hd, bool_xor_comm]
          exact congrFun hw0 j
        have hc0 := hA c hvc
        have hcd := congrFun hc0 ⟨d, Nat.lt_succ_self d⟩
        simp [c, vecZero] at hcd
      rcases exists_ne_zero_of_vec_ne hw with ⟨j0, hwj0⟩
      let uLast : Vec n := vecAdd (basisVec n j0.val) (matMulVec R' (fun i => A' i j0))
      have hAu : matMulVec A' uLast = vecZero d := by
        rw [matMulVec_add_right, matMulVec_basis, ← matMulVec_assoc, hAR', matMulVec_id, vecAdd_self]
      have hLastU : vecDot aLast uLast = true := by
        rw [vecDot_add_right, vecDot_basis_right, ← vecDot_vecMulMat_eq_matMulVec]
        have hq : vecDot q (fun i => A' i j0) = vecMulMat q A' j0 := by
          unfold vecDot vecMulMat
          apply foldXor_congr; intro i hi; simp [hi]
        rw [hq]
        exact hwj0
      let colQ : Vec d := fun k => vecDot aLast (fun t => R' t k)
      let R : Mat n (d + 1) := fun t k =>
        if hk : k.val < d then
          xor (R' t ⟨k.val, hk⟩) (if colQ ⟨k.val, hk⟩ then uLast t else false)
        else
          uLast t
      refine ⟨R, ?_⟩
      funext i k
      by_cases hi : i.val < d
      · by_cases hk : k.val < d
        · have hRcol : (fun t => R t k) = vecAdd (fun t => R' t ⟨k.val, hk⟩)
              (if colQ ⟨k.val, hk⟩ then uLast else vecZero n) := by
            funext t
            simp only [R, hk, ↓reduceDIte, vecAdd]
            cases colQ ⟨k.val, hk⟩ <;> simp [vecZero]
          have hdot : matMul A R i k = vecDot (A' ⟨i.val, hi⟩) (fun t => R t k) := rfl
          rw [hdot, hRcol, vecDot_add_right]
          have h1 : vecDot (A' ⟨i.val, hi⟩) (fun t => R' t ⟨k.val, hk⟩) = idMat d ⟨i.val, hi⟩ ⟨k.val, hk⟩ :=
            congrFun (congrFun hAR' ⟨i.val, hi⟩) ⟨k.val, hk⟩
          have h2 : vecDot (A' ⟨i.val, hi⟩) (if colQ ⟨k.val, hk⟩ then uLast else vecZero n) = false := by
            cases colQ ⟨k.val, hk⟩
            · exact vecDot_zero_right _
            · change matMulVec A' uLast ⟨i.val, hi⟩ = false
              rw [congrFun hAu ⟨i.val, hi⟩]; rfl
          rw [h1, h2, bool_xor_false]
          simp [idMat]
        · have hkEq : k.val = d := by omega
          have hRcol : (fun t => R t k) = uLast := by
            funext t; simp [R, hk]
          have hdot : matMul A R i k = vecDot (A i) (fun t => R t k) := rfl
          have hAi' : A i = A' ⟨i.val, hi⟩ := rfl
          rw [hdot, hAi', hRcol]
          have hne : i.val ≠ k.val := by omega
          simp only [idMat, hne, decide_false]
          change matMulVec A' uLast ⟨i.val, hi⟩ = false
          rw [congrFun hAu ⟨i.val, hi⟩]; rfl
      · have hiEq : i.val = d := by omega
        have hAi : A i = aLast := by
          have : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hiEq
          subst this; rfl
        by_cases hk : k.val < d
        · have hRcol : (fun t => R t k) = vecAdd (fun t => R' t ⟨k.val, hk⟩)
              (if colQ ⟨k.val, hk⟩ then uLast else vecZero n) := by
            funext t; simp only [R, hk, ↓reduceDIte, vecAdd]
            cases colQ ⟨k.val, hk⟩ <;> simp [vecZero]
          have hdot : matMul A R i k = vecDot aLast (fun t => R t k) := by
            change vecDot (A i) (fun t => R t k) = _; rw [hAi]
          rw [hdot, hRcol, vecDot_add_right]
          have hcQ : vecDot aLast (fun t => R' t ⟨k.val, hk⟩) = colQ ⟨k.val, hk⟩ := rfl
          rw [hcQ]
          have hne : i.val ≠ k.val := by omega
          simp only [idMat, hne, decide_false]
          cases hb : colQ ⟨k.val, hk⟩
          · simp [vecDot_zero_right]
          · simp [hLastU]
        · have hkEq : k.val = d := by omega
          have hRcol : (fun t => R t k) = uLast := by funext t; simp [R, hk]
          have hdot : matMul A R i k = vecDot aLast uLast := by
            change vecDot (A i) (fun t => R t k) = _; rw [hAi, hRcol]
          rw [hdot, hLastU]
          have heq : i.val = k.val := by omega
          simp [idMat, heq]

private theorem fullRank_mul_right_inv {r k c : Nat} (A : Mat r k) (P : Mat k c) (Q : Mat c k)
    (hA : FullRank A) (hPQ : matMul P Q = idMat k) : FullRank (matMul A P) := by
  intro x hx
  have h1 : vecMulMat (vecMulMat x (matMul A P)) Q = vecZero k := by
    rw [hx]; exact vecMulMat_zero_left Q
  rw [vecMulMat_assoc, matMul_assoc, hPQ, matMul_id_right] at h1
  exact hA x h1

private theorem fullRank_mul_left_inv {r c : Nat} (P Q : Mat r r) (A : Mat r c)
    (hPQ : matMul P Q = idMat r) (hA : FullRank A) : FullRank (matMul P A) := by
  intro x hx
  rw [← vecMulMat_assoc] at hx
  have hxp := hA (vecMulMat x P) hx
  have h2 := congrArg (fun v => vecMulMat v Q) hxp
  rw [vecMulMat_assoc, hPQ, vecMulMat_id, vecMulMat_zero_left] at h2
  exact h2

private def snocVec {n : Nat} (v : Vec n) (b : Bool) : Vec (n + 1) :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else b

private theorem snocVec_eq_iff {n : Nat} (v1 v2 : Vec n) (b1 b2 : Bool) :
    snocVec v1 b1 = snocVec v2 b2 ↔ v1 = v2 ∧ b1 = b2 := by
  constructor
  · intro h
    refine ⟨funext fun ⟨i, hi⟩ => ?_, ?_⟩
    · have hi1 := congrFun h ⟨i, Nat.lt_succ_of_lt hi⟩
      simpa [snocVec, hi] using hi1
    · have hn := congrFun h ⟨n, Nat.lt_succ_self n⟩
      simpa [snocVec] using hn
  · rintro ⟨rfl, rfl⟩; rfl

private theorem vec_eq_snoc {n : Nat} (w : Vec (n + 1)) :
    w = snocVec (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (w ⟨n, Nat.lt_succ_self n⟩) := by
  funext ⟨i, hi⟩
  by_cases h : i < n
  · simp [snocVec, h]
  · have heq : i = n := by omega
    subst heq; simp [snocVec]

private def allVecs : (n : Nat) → List (Vec n)
  | 0 => [fun _ => false]
  | n + 1 => (allVecs n).flatMap (fun v => [snocVec v false, snocVec v true])

private theorem length_allVecs (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allVecs, length_flatMap_const (allVecs n) _ 2 (fun _ _ => rfl), ih, Nat.pow_succ]

private theorem mem_allVecs : ∀ (n : Nat) (v : Vec n), v ∈ allVecs n
  | 0, v => by
      have : v = (fun _ => false) := funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      subst this; simp [allVecs]
  | n + 1, w => by
      rw [vec_eq_snoc w, allVecs, List.mem_flatMap]
      refine ⟨fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, mem_allVecs n _, ?_⟩
      cases w ⟨n, Nat.lt_succ_self n⟩ <;> simp

private theorem nodup_allVecs (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
      apply nodup_flatMap_disj _ ih
      · intro v _
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, by simp⟩
        rcases List.mem_cons.mp hm with he | hm'
        · exact absurd ((snocVec_eq_iff v v false true).mp he).2 (by decide)
        · cases hm'
      · intro v1 _ v2 _ hne z hz1 hz2
        simp only [List.mem_cons] at hz1 hz2
        rcases hz1 with rfl | rfl | hz1'
        · rcases hz2 with h | h | hz2'
          · exact hne ((snocVec_eq_iff _ _ _ _).mp h).1
          · exact absurd ((snocVec_eq_iff _ _ _ _).mp h).2 (by decide)
          · cases hz2'
        · rcases hz2 with h | h | hz2'
          · exact absurd ((snocVec_eq_iff _ _ _ _).mp h).2 (by decide)
          · exact hne ((snocVec_eq_iff _ _ _ _).mp h).1
          · cases hz2'
        · cases hz1'

private def snocRow {r c : Nat} (A : Mat r c) (v : Vec c) : Mat (r + 1) c :=
  fun i => if h : i.val < r then A ⟨i.val, h⟩ else v

private theorem snocRow_eq_iff {r c : Nat} (A1 A2 : Mat r c) (v1 v2 : Vec c) :
    snocRow A1 v1 = snocRow A2 v2 ↔ A1 = A2 ∧ v1 = v2 := by
  constructor
  · intro h
    refine ⟨funext fun ⟨i, hi⟩ => ?_, ?_⟩
    · have hi1 := congrFun h ⟨i, Nat.lt_succ_of_lt hi⟩
      simpa [snocRow, hi] using hi1
    · have hr := congrFun h ⟨r, Nat.lt_succ_self r⟩
      simpa [snocRow] using hr
  · rintro ⟨rfl, rfl⟩; rfl

private theorem mat_eq_snocRow {r c : Nat} (M : Mat (r + 1) c) :
    M = snocRow (fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (M ⟨r, Nat.lt_succ_self r⟩) := by
  funext ⟨i, hi⟩
  by_cases h : i < r
  · simp [snocRow, h]
  · have heq : i = r := by omega
    subst heq; simp [snocRow]

private def allMats : (r c : Nat) → List (Mat r c)
  | 0, _ => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | r + 1, c => (allMats r c).flatMap (fun A => (allVecs c).map (snocRow A))

private theorem length_allMats (r c : Nat) : (allMats r c).length = 2 ^ (r * c) := by
  induction r with
  | zero => simp [allMats]
  | succ r ih =>
      rw [allMats, length_flatMap_const (allMats r c) _ (2 ^ c)
        (fun _ _ => by rw [List.length_map, length_allVecs]),
        ih, ← Nat.pow_add, Nat.add_mul, Nat.one_mul]

private theorem mem_allMats : ∀ (r c : Nat) (M : Mat r c), M ∈ allMats r c
  | 0, _, M => by
      have : M = (fun i => absurd i.isLt (Nat.not_lt_zero _)) :=
        funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      subst this; simp [allMats]
  | r + 1, c, M => by
      rw [mat_eq_snocRow M, allMats, List.mem_flatMap]
      refine ⟨fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, mem_allMats r c _, ?_⟩
      rw [List.mem_map]
      exact ⟨M ⟨r, Nat.lt_succ_self r⟩, mem_allVecs c _, rfl⟩

private theorem nodup_allMats (r c : Nat) : (allMats r c).Nodup := by
  induction r with
  | zero => simp [allMats]
  | succ r ih =>
      apply nodup_flatMap_disj _ ih
      · intro A _
        exact nodup_map_inj (snocRow A) (nodup_allVecs c) fun _ _ _ _ h =>
          ((snocRow_eq_iff A A _ _).mp h).2
      · intro A1 _ A2 _ hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨v1, _, rfl⟩
        rcases hz2 with ⟨v2, _, h⟩
        exact hne ((snocRow_eq_iff A1 A2 v1 v2).mp h.symm).1

private theorem fullRank_kernel_fiber {d r : Nat} (Z : Mat d r) (hZ : FullRank Z) (y : Vec d) :
    ((allVecs r).filter (fun x => decide (matMulVec Z x = y))).length =
    ((allVecs r).filter (fun k => decide (matMulVec Z k = vecZero d))).length ∧
    ((allVecs r).filter (fun k => decide (matMulVec Z k = vecZero d))).length * 2 ^ d = 2 ^ r := by
  rcases fullRank_right_inv d r Z hZ with ⟨R, hZR⟩
  let ker := (allVecs r).filter (fun k => decide (matMulVec Z k = vecZero d))
  let fib := (allVecs r).filter (fun x => decide (matMulVec Z x = y))
  have hndKer : ker.Nodup := nodup_filter _ (nodup_allVecs r)
  have hndFib : fib.Nodup := nodup_filter _ (nodup_allVecs r)
  have hfib_eq : ker.length = fib.length := by
    apply length_bij ker fib (fun k => vecAdd (matMulVec R y) k) hndKer hndFib
    · intro k hk
      have hkm := List.mem_filter.mp hk
      have hzk : matMulVec Z k = vecZero d := of_decide_eq_true hkm.2
      refine List.mem_filter.mpr ⟨mem_allVecs r _, decide_eq_true_eq.mpr ?_⟩
      rw [matMulVec_add_right, ← matMulVec_assoc, hZR, matMulVec_id, hzk, vecAdd_zero]
    · intro x hx
      have hxm := List.mem_filter.mp hx
      have hzx : matMulVec Z x = y := of_decide_eq_true hxm.2
      refine ⟨vecAdd (matMulVec R y) x, ?_, ?_⟩
      · refine List.mem_filter.mpr ⟨mem_allVecs r _, decide_eq_true_eq.mpr ?_⟩
        rw [matMulVec_add_right, ← matMulVec_assoc, hZR, matMulVec_id, hzx, vecAdd_self]
      · rw [← vecAdd_assoc, vecAdd_self, vecZero_add]
    · intro k1 _ k2 _ h
      have h' := congrArg (vecAdd (matMulVec R y)) h
      simpa [← vecAdd_assoc, vecAdd_self, vecZero_add] using h'
  have hprod : ker.length * 2 ^ d = 2 ^ r := by
    rw [← length_allVecs d, ← length_allVecs r]
    let pairs := ker.flatMap (fun k => (allVecs d).map (fun v => (k, v)))
    have hndPairs : pairs.Nodup := by
      apply nodup_flatMap_disj _ hndKer
      · intro k _
        exact nodup_map_inj (fun v => (k, v)) (nodup_allVecs d) fun _ _ _ _ h => (Prod.mk.inj h).2
      · intro k1 _ k2 _ hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨v1, _, rfl⟩
        rcases hz2 with ⟨v2, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    have hlenP : pairs.length = ker.length * (allVecs d).length := by
      apply length_flatMap_const ker _ (allVecs d).length
      intro _ _; simp [List.length_map]
    rw [← hlenP]
    apply length_bij pairs (allVecs r) (fun kv => vecAdd (matMulVec R kv.2) kv.1) hndPairs (nodup_allVecs r)
    · intro kv _; exact mem_allVecs r _
    · intro x _
      refine ⟨(vecAdd (matMulVec R (matMulVec Z x)) x, matMulVec Z x), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨vecAdd (matMulVec R (matMulVec Z x)) x, ?_, ?_⟩
        · refine List.mem_filter.mpr ⟨mem_allVecs r _, decide_eq_true_eq.mpr ?_⟩
          rw [matMulVec_add_right, ← matMulVec_assoc, hZR, matMulVec_id, vecAdd_self]
        · rw [List.mem_map]; exact ⟨matMulVec Z x, mem_allVecs d _, rfl⟩
      · simp only; rw [← vecAdd_assoc, vecAdd_self, vecZero_add]
    · intro kv1 hkv1 kv2 hkv2 heq
      rw [List.mem_flatMap] at hkv1 hkv2
      rcases hkv1 with ⟨k1, hk1, hv1⟩
      rcases List.mem_map.mp hv1 with ⟨v1, _, rfl⟩
      rcases hkv2 with ⟨k2, hk2, hv2⟩
      rcases List.mem_map.mp hv2 with ⟨v2, _, rfl⟩
      have hzk1 : matMulVec Z k1 = vecZero d := of_decide_eq_true (List.mem_filter.mp hk1).2
      have hzk2 : matMulVec Z k2 = vecZero d := of_decide_eq_true (List.mem_filter.mp hk2).2
      have hz := congrArg (matMulVec Z) heq
      simp only [matMulVec_add_right, ← matMulVec_assoc, hZR, matMulVec_id, hzk1, hzk2,
        vecAdd_zero] at hz
      subst hz
      have h' := congrArg (vecAdd (matMulVec R v1)) heq
      simp only [← vecAdd_assoc, vecAdd_self, vecZero_add] at h'
      subst h'
      rfl
  exact ⟨hfib_eq.symm, hprod⟩

/-! ## Section 3: Unit Triangular Groups `UT_+(n)`, `LT_+(n)` and Block Splits -/

def IsUnitUpper {n : Nat} (U : Mat n n) : Prop :=
  ∀ i j : Fin n, (j.val < i.val → U i j = false) ∧ (i.val = j.val → U i j = true)

def IsUnitLower {n : Nat} (L : Mat n n) : Prop :=
  IsUnitUpper (transpose L)

private def snocUT {n : Nat} (U' : Mat n n) (v : Vec n) : Mat (n + 1) (n + 1) :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then U' ⟨i.val, hi⟩ ⟨j.val, hj⟩ else v ⟨i.val, hi⟩
    else
      decide (j.val = n)

private theorem snocUT_eq_iff {n : Nat} (U1 U2 : Mat n n) (v1 v2 : Vec n) :
    snocUT U1 v1 = snocUT U2 v2 ↔ U1 = U2 ∧ v1 = v2 := by
  constructor
  · intro h
    refine ⟨funext fun ⟨i, hi⟩ => funext fun ⟨j, hj⟩ => ?_, funext fun ⟨i, hi⟩ => ?_⟩
    · have hij := congrFun (congrFun h ⟨i, Nat.lt_succ_of_lt hi⟩) ⟨j, Nat.lt_succ_of_lt hj⟩
      simpa [snocUT, hi, hj] using hij
    · have hin := congrFun (congrFun h ⟨i, Nat.lt_succ_of_lt hi⟩) ⟨n, Nat.lt_succ_self n⟩
      simpa [snocUT, hi] using hin
  · rintro ⟨rfl, rfl⟩; rfl

private theorem isUnitUpper_snocUT {n : Nat} (U' : Mat n n) (v : Vec n) :
    IsUnitUpper (snocUT U' v) ↔ IsUnitUpper U' := by
  constructor
  · intro h i j
    have hij := h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    simpa [snocUT, i.isLt, j.isLt] using hij
  · intro h i j
    constructor
    · intro hji
      by_cases hi : i.val < n
      · have hj : j.val < n := Nat.lt_trans hji hi
        simp only [snocUT, hi, ↓reduceDIte, hj]
        exact (h ⟨i.val, hi⟩ ⟨j.val, hj⟩).1 hji
      · have hie : i.val = n := by omega
        have hj : j.val ≠ n := by omega
        simp [snocUT, hi, hj]
    · intro hij
      by_cases hi : i.val < n
      · have hj : j.val < n := hij ▸ hi
        simp only [snocUT, hi, ↓reduceDIte, hj]
        exact (h ⟨i.val, hi⟩ ⟨j.val, hj⟩).2 hij
      · have hjn : j.val = n := by omega
        simp [snocUT, hi, hjn]

private theorem ut_eq_snocUT {n : Nat} (U : Mat (n + 1) (n + 1)) (hU : IsUnitUpper U) :
    U = snocUT (fun i j => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun i => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hin : i < n
  · by_cases hjn : j < n
    · simp [snocUT, hin, hjn]
    · have hjEq : j = n := by omega
      subst hjEq; simp [snocUT, hin]
  · have hiEq : i = n := by omega
    have hni : ¬ (i < n) := hin
    simp only [snocUT, hni, ↓reduceDIte]
    by_cases hjn : j = n
    · have h1 := (hU ⟨i, hi⟩ ⟨j, hj⟩).2 (hiEq.trans hjn.symm)
      rw [h1]; simp [hjn]
    · have hjlt : j < i := by omega
      have h1 := (hU ⟨i, hi⟩ ⟨j, hj⟩).1 hjlt
      rw [h1]; simp [hjn]

private def triCount : Nat → Nat
  | 0 => 0
  | n + 1 => triCount n + n

private def allUT : (n : Nat) → List (Mat n n)
  | 0 => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | n + 1 => (allUT n).flatMap (fun U' => (allVecs n).map (snocUT U'))

private theorem length_allUT (n : Nat) : (allUT n).length = 2 ^ triCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allUT, length_flatMap_const (allUT n) _ (2 ^ n)
        (fun _ _ => by rw [List.length_map, length_allVecs]),
        ih, triCount, Nat.pow_add]

private theorem mem_allUT : ∀ (n : Nat) (U : Mat n n), U ∈ allUT n ↔ IsUnitUpper U
  | 0, U => by
      have h0 : U = (fun i => absurd i.isLt (Nat.not_lt_zero _)) :=
        funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      subst h0
      simp [allUT, IsUnitUpper]
  | n + 1, U => by
      constructor
      · intro h
        rw [allUT, List.mem_flatMap] at h
        rcases h with ⟨U', hU', hv⟩
        rw [List.mem_map] at hv
        rcases hv with ⟨v, _, rfl⟩
        exact (isUnitUpper_snocUT U' v).mpr ((mem_allUT n U').mp hU')
      · intro hU
        rw [ut_eq_snocUT U hU, allUT, List.mem_flatMap]
        refine ⟨fun i j => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
          (mem_allUT n _).mpr (fun i j => hU ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), ?_⟩
        rw [List.mem_map]
        exact ⟨_, mem_allVecs n _, rfl⟩

private theorem nodup_allUT (n : Nat) : (allUT n).Nodup := by
  induction n with
  | zero => simp [allUT]
  | succ n ih =>
      apply nodup_flatMap_disj _ ih
      · intro U' _
        exact nodup_map_inj (snocUT U') (nodup_allVecs n) fun _ _ _ _ h =>
          ((snocUT_eq_iff U' U' _ _).mp h).2
      · intro U1 _ U2 _ hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨v1, _, rfl⟩
        rcases hz2 with ⟨v2, _, h⟩
        exact hne ((snocUT_eq_iff U1 U2 v1 v2).mp h.symm).1

private def allLT (n : Nat) : List (Mat n n) := (allUT n).map transpose

private theorem length_allLT (n : Nat) : (allLT n).length = 2 ^ triCount n := by
  rw [allLT, List.length_map, length_allUT]

private theorem mem_allLT (n : Nat) (L : Mat n n) : L ∈ allLT n ↔ IsUnitLower L := by
  rw [allLT, List.mem_map, IsUnitLower]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact (mem_allUT n U).mp hU
  · intro hL
    exact ⟨transpose L, (mem_allUT n _).mpr hL, rfl⟩

private theorem nodup_allLT (n : Nat) : (allLT n).Nodup := by
  apply nodup_map_inj transpose (nodup_allUT n)
  intro U1 _ U2 _ h
  exact congrArg transpose h

private def invUT : {n : Nat} → Mat n n → Mat n n
  | 0, U => U
  | n + 1, U =>
      let U' : Mat n n := fun i j => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let v : Vec n := fun i => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
      let W := invUT U'
      snocUT W (matMulVec W v)

private theorem isUnitUpper_invUT : ∀ {n : Nat} (U : Mat n n), IsUnitUpper U → IsUnitUpper (invUT U)
  | 0, U, hU => hU
  | n + 1, U, hU => by
      let U' : Mat n n := fun i j => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hU' : IsUnitUpper U' := fun i j =>
        hU ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      exact (isUnitUpper_snocUT _ _).mpr (isUnitUpper_invUT U' hU')

private theorem matMul_snocUT {n : Nat} (U1 U2 : Mat n n) (v1 v2 : Vec n) :
    matMul (snocUT U1 v1) (snocUT U2 v2) =
    snocUT (matMul U1 U2) (vecAdd (matMulVec U1 v2) v1) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hin : i < n
  · by_cases hjn : j < n
    · have hs : foldXor (n + 1) (fun t => if ht : t < n + 1 then
          snocUT U1 v1 ⟨i, hi⟩ ⟨t, ht⟩ && snocUT U2 v2 ⟨t, ht⟩ ⟨j, hj⟩ else false) =
          xor (matMul U1 U2 ⟨i, hin⟩ ⟨j, hjn⟩) false := by
        simp only [foldXor]
        have hl : snocUT U2 v2 ⟨n, Nat.lt_succ_self n⟩ ⟨j, hj⟩ = false := by
          simp [snocUT, Nat.ne_of_lt hjn]
        simp only [Nat.lt_succ_self n, ↓reduceDIte, hl, Bool.and_false]
        congr 1
        apply foldXor_congr; intro t ht
        simp only [ht, Nat.lt_succ_of_lt ht, ↓reduceDIte, snocUT, hin, hjn]
      change foldXor (n + 1) _ = snocUT (matMul U1 U2) (vecAdd (matMulVec U1 v2) v1) ⟨i, hi⟩ ⟨j, hj⟩
      rw [hs, bool_xor_false]
      simp [snocUT, hin, hjn]
    · have hjEq : j = n := by omega
      have hnj : ¬ (j < n) := hjn
      have hs : foldXor (n + 1) (fun t => if ht : t < n + 1 then
          snocUT U1 v1 ⟨i, hi⟩ ⟨t, ht⟩ && snocUT U2 v2 ⟨t, ht⟩ ⟨j, hj⟩ else false) =
          xor (matMulVec U1 v2 ⟨i, hin⟩) (v1 ⟨i, hin⟩) := by
        simp only [foldXor]
        have hl1 : snocUT U1 v1 ⟨i, hi⟩ ⟨n, Nat.lt_succ_self n⟩ = v1 ⟨i, hin⟩ := by
          simp [snocUT, hin]
        have hl2 : snocUT U2 v2 ⟨n, Nat.lt_succ_self n⟩ ⟨j, hj⟩ = true := by
          simp [snocUT, hjEq]
        simp only [Nat.lt_succ_self n, ↓reduceDIte, hl1, hl2, Bool.and_true]
        congr 1
        apply foldXor_congr; intro t ht
        simp only [ht, Nat.lt_succ_of_lt ht, ↓reduceDIte, snocUT, hin, hnj]
      change foldXor (n + 1) _ = snocUT (matMul U1 U2) (vecAdd (matMulVec U1 v2) v1) ⟨i, hi⟩ ⟨j, hj⟩
      rw [hs]
      simp [snocUT, hin, hnj, vecAdd]
  · have hiEq : i = n := by omega
    have hni : ¬ (i < n) := hin
    have hs : foldXor (n + 1) (fun t => if ht : t < n + 1 then
        snocUT U1 v1 ⟨i, hi⟩ ⟨t, ht⟩ && snocUT U2 v2 ⟨t, ht⟩ ⟨j, hj⟩ else false) =
        xor false (snocUT U2 v2 ⟨n, Nat.lt_succ_self n⟩ ⟨j, hj⟩) := by
      simp only [foldXor]
      have hl : snocUT U1 v1 ⟨i, hi⟩ ⟨n, Nat.lt_succ_self n⟩ = true := by simp [snocUT, hni]
      have h2eq : snocUT U2 v2 ⟨n, Nat.lt_succ_self n⟩ ⟨j, hj⟩ = decide (j = n) := by
        simp [snocUT]
      simp only [Nat.lt_succ_self n, ↓reduceDIte, hl, Bool.true_and, h2eq]
      congr 1
      rw [foldXor_congr (g := fun _ => false) (fun t ht => by
        simp [ht, hni, snocUT, Nat.ne_of_lt ht])]
      exact foldXor_false n
    change foldXor (n + 1) _ = snocUT (matMul U1 U2) (vecAdd (matMulVec U1 v2) v1) ⟨i, hi⟩ ⟨j, hj⟩
    rw [hs, bool_false_xor]
    simp only [snocUT, hni, ↓reduceDIte, Nat.lt_irrefl]

private theorem idMat_eq_snocUT (n : Nat) :
    idMat (n + 1) = snocUT (idMat n) (vecZero n) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hin : i < n
  · by_cases hjn : j < n
    · simp [idMat, snocUT, hin, hjn]
    · have hjEq : j = n := by omega
      have hne : i ≠ j := by omega
      simp [idMat, snocUT, hin, hjn, hne, vecZero]
  · have hiEq : i = n := by omega
    subst hiEq
    simp [idMat, snocUT, eq_comm]

private theorem mul_invUT : ∀ {n : Nat} (U : Mat n n), IsUnitUpper U → matMul U (invUT U) = idMat n
  | 0, _, _ => funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, U, hU => by
      let U' : Mat n n := fun i j => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let v : Vec n := fun i => U ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
      have hU' : IsUnitUpper U' := fun i j =>
        hU ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hinv : matMul U' (invUT U') = idMat n := mul_invUT U' hU'
      have heq := ut_eq_snocUT U hU
      have hinvU : invUT U = snocUT (invUT U') (matMulVec (invUT U') v) := rfl
      have heqM : matMul U (invUT U) = matMul (snocUT U' v) (snocUT (invUT U') (matMulVec (invUT U') v)) := by
        have h1 := congrArg (fun X => matMul X (invUT U)) heq
        rw [hinvU] at h1
        exact h1
      rw [heqM, matMul_snocUT, hinv, ← matMulVec_assoc, hinv, matMulVec_id, vecAdd_self, ← idMat_eq_snocUT]

private theorem invUT_mul {n : Nat} (U : Mat n n) (hU : IsUnitUpper U) :
    matMul (invUT U) U = idMat n ∧ invUT (invUT U) = U := by
  let V := invUT U
  have hV : IsUnitUpper V := isUnitUpper_invUT U hU
  let W := invUT V
  have hUV : matMul U V = idMat n := mul_invUT U hU
  have hVW : matMul V W = idMat n := mul_invUT V hV
  have hUW : U = W := by
    calc U = matMul U (idMat n) := (matMul_id_right U).symm
      _ = matMul U (matMul V W) := by rw [hVW]
      _ = matMul (matMul U V) W := (matMul_assoc U V W).symm
      _ = matMul (idMat n) W := by rw [hUV]
      _ = W := matMul_id_left W
  refine ⟨?_, hUW.symm⟩
  rw [← hUW] at hVW
  exact hVW

private def invLT {n : Nat} (L : Mat n n) : Mat n n := transpose (invUT (transpose L))

private theorem isUnitLower_invLT {n : Nat} (L : Mat n n) (hL : IsUnitLower L) :
    IsUnitLower (invLT L) := by
  rw [IsUnitLower, invLT, transpose_transpose]
  exact isUnitUpper_invUT (transpose L) hL

private theorem mul_invLT {n : Nat} (L : Mat n n) (hL : IsUnitLower L) :
    matMul L (invLT L) = idMat n := by
  have h := congrArg transpose (invUT_mul (transpose L) hL).1
  rw [transpose_mul, transpose_id, transpose_transpose] at h
  exact h

private theorem invLT_mul {n : Nat} (L : Mat n n) (hL : IsUnitLower L) :
    matMul (invLT L) L = idMat n := by
  have h := congrArg transpose (mul_invUT (transpose L) hL)
  rw [transpose_mul, transpose_id, transpose_transpose] at h
  exact h

-- Block split operations for m = d + r
private def leftVec {d r : Nat} (v : Vec (d + r)) : Vec d :=
  fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩

private def rightVec {d r : Nat} (v : Vec (d + r)) : Vec r :=
  fun j => v ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩

private def hcatVec {d r : Nat} (u : Vec d) (w : Vec r) : Vec (d + r) :=
  fun j => if hj : j.val < d then u ⟨j.val, hj⟩ else w ⟨j.val - d, by omega⟩

private def topRows {c : Nat} (d r : Nat) (A : Mat (d + r) c) : Mat d c :=
  fun i j => A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩ j

private def hcatMat {d c1 c2 : Nat} (A : Mat d c1) (B : Mat d c2) : Mat d (c1 + c2) :=
  fun i j => hcatVec (A i) (B i) j

private def leftCols {k : Nat} (d r : Nat) (A : Mat k (d + r)) : Mat k d :=
  fun i j => leftVec (A i) j

private def rightCols {k : Nat} (d r : Nat) (A : Mat k (d + r)) : Mat k r :=
  fun i j => rightVec (A i) j

private theorem hcatMat_left_right {k d r : Nat} (A : Mat k (d + r)) :
    hcatMat (leftCols d r A) (rightCols d r A) = A := by
  funext i ⟨j, hj⟩
  by_cases hjd : j < d
  · simp [hcatMat, hcatVec, leftCols, leftVec, hjd]
  · simp only [hcatMat, hcatVec, rightCols, rightVec, hjd, ↓reduceDIte]
    have heq : d + (j - d) = j := by omega
    congr 1; exact Fin.ext heq

private theorem leftCols_hcatMat {k d r : Nat} (A : Mat k d) (B : Mat k r) :
    leftCols d r (hcatMat A B) = A := by
  funext i ⟨j, hj⟩; simp [leftCols, leftVec, hcatMat, hcatVec, hj]

private theorem rightCols_hcatMat {k d r : Nat} (A : Mat k d) (B : Mat k r) :
    rightCols d r (hcatMat A B) = B := by
  funext i ⟨j, hj⟩
  have hn : ¬ (d + j < d) := by omega
  simp [rightCols, rightVec, hcatMat, hcatVec, hn]

private theorem matMul_hcat_left {a b c d : Nat} (P : Mat a b) (Q1 : Mat b c) (Q2 : Mat b d) :
    matMul P (hcatMat Q1 Q2) = hcatMat (matMul P Q1) (matMul P Q2) := by
  funext i ⟨j, hj⟩
  by_cases hjc : j < c
  · simp only [hcatMat, hcatVec, hjc, ↓reduceDIte]
    apply foldXor_congr; intro t ht; simp [ht, hcatMat, hcatVec, hjc]
  · simp only [hcatMat, hcatVec, hjc, ↓reduceDIte]
    apply foldXor_congr; intro t ht; simp [ht, hcatMat, hcatVec, hjc]

private theorem matMul_hcat_right {a b c d : Nat} (P : Mat a b) (Q1 : Mat b c) (Q2 : Mat b d) :
    hcatMat (matMul P Q1) (matMul P Q2) = matMul P (hcatMat Q1 Q2) :=
  (matMul_hcat_left P Q1 Q2).symm

private theorem hcatMat_add {a c1 c2 : Nat} (A1 B1 : Mat a c1) (A2 B2 : Mat a c2) :
    matAdd (hcatMat A1 A2) (hcatMat B1 B2) = hcatMat (matAdd A1 B1) (matAdd A2 B2) := by
  funext i ⟨j, hj⟩
  by_cases h : j < c1 <;> simp [matAdd, hcatMat, hcatVec, h]

private theorem topRows_mul {d r k c : Nat} (A : Mat (d + r) k) (B : Mat k c) :
    topRows d r (matMul A B) = matMul (topRows d r A) B := rfl

private theorem fullRank_rightCols {d r : Nat} (M1 : Mat d d) (M2 : Mat d r)
    (hM2 : FullRank M2) : FullRank (hcatMat M1 M2) := by
  intro x hx
  apply hM2 x
  funext ⟨j, hj⟩
  have hx' := congrFun hx ⟨d + j, Nat.add_lt_add_left hj d⟩
  have hn : ¬ (d + j < d) := by omega
  change foldXor d (fun i => if hi : i < d then x ⟨i, hi⟩ && M2 ⟨i, hi⟩ ⟨j, hj⟩ else false) = false
  have heq : foldXor d (fun i => if hi : i < d then x ⟨i, hi⟩ && M2 ⟨i, hi⟩ ⟨j, hj⟩ else false) =
      vecMulMat x (hcatMat M1 M2) ⟨d + j, Nat.add_lt_add_left hj d⟩ := by
    apply foldXor_congr; intro i hi
    simp [hi, hcatMat, hcatVec, hn]
  rw [heq, hx']; rfl

private def joinUT {d r : Nat} (T2 : Mat d d) (B : Mat d r) (U22 : Mat r r) :
    Mat (d + r) (d + r) :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then T2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else B ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩
    else
      if hj : j.val < d then false else U22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

private def joinLT {d r : Nat} (L11 : Mat d d) (L21 : Mat r d) (L22 : Mat r r) :
    Mat (d + r) (d + r) :=
  transpose (joinUT (transpose L11) (transpose L21) (transpose L22))

private theorem topRows_joinUT {d r : Nat} (T2 : Mat d d) (B : Mat d r) (U22 : Mat r r) :
    topRows d r (joinUT T2 B U22) = hcatMat T2 B := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  have hid : i < d := hi
  by_cases hjd : j < d
  · simp [topRows, joinUT, hcatMat, hcatVec, hid, hjd]
  · simp [topRows, joinUT, hcatMat, hcatVec, hid, hjd]

private theorem isUnitUpper_joinUT {d r : Nat} (T2 : Mat d d) (B : Mat d r) (U22 : Mat r r) :
    IsUnitUpper (joinUT T2 B U22) ↔ IsUnitUpper T2 ∧ IsUnitUpper U22 := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have hij := h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d r)⟩
      simpa [joinUT, i.isLt, j.isLt] using hij
    · have hij := h ⟨d + i.val, Nat.add_lt_add_left i.isLt d⟩
        ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
      have hni : ¬ (d + i.val < d) := by omega
      have hnj : ¬ (d + j.val < d) := by omega
      constructor
      · intro hji
        simpa [joinUT, hni, hnj] using hij.1 (Nat.add_lt_add_left hji d)
      · intro hji
        simpa [joinUT, hni, hnj] using hij.2 (congrArg (d + ·) hji)
  · rintro ⟨hT2, hU22⟩ i j
    constructor
    · intro hji
      by_cases hi : i.val < d
      · have hj : j.val < d := Nat.lt_trans hji hi
        simp only [joinUT, hi, ↓reduceDIte, hj]
        exact (hT2 ⟨i.val, hi⟩ ⟨j.val, hj⟩).1 hji
      · by_cases hj : j.val < d
        · simp [joinUT, hi, hj]
        · simp only [joinUT, hi, ↓reduceDIte, hj]
          exact (hU22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩).1 (by dsimp; omega)
    · intro hij
      by_cases hi : i.val < d
      · have hj : j.val < d := hij ▸ hi
        simp only [joinUT, hi, ↓reduceDIte, hj]
        exact (hT2 ⟨i.val, hi⟩ ⟨j.val, hj⟩).2 hij
      · have hj : ¬ (j.val < d) := fun hc => hi (hij ▸ hc)
        simp only [joinUT, hi, ↓reduceDIte, hj]
        exact (hU22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩).2 (by dsimp; omega)

private theorem isUnitLower_joinLT {d r : Nat} (L11 : Mat d d) (L21 : Mat r d) (L22 : Mat r r) :
    IsUnitLower (joinLT L11 L21 L22) ↔ IsUnitLower L11 ∧ IsUnitLower L22 := by
  rw [IsUnitLower, joinLT, transpose_transpose, isUnitUpper_joinUT]
  rfl

private theorem joinUT_eq_iff {d r : Nat} (T1 T2 : Mat d d) (B1 B2 : Mat d r) (U1 U2 : Mat r r) :
    joinUT T1 B1 U1 = joinUT T2 B2 U2 ↔ T1 = T2 ∧ B1 = B2 ∧ U1 = U2 := by
  constructor
  · intro h
    refine ⟨funext fun ⟨i, hi⟩ => funext fun ⟨j, hj⟩ => ?_,
      funext fun ⟨i, hi⟩ => funext fun ⟨j, hj⟩ => ?_,
      funext fun ⟨i, hi⟩ => funext fun ⟨j, hj⟩ => ?_⟩
    · have hij := congrFun (congrFun h ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right d r)⟩)
        ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right d r)⟩
      simpa [joinUT, hi, hj] using hij
    · have hij := congrFun (congrFun h ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right d r)⟩)
        ⟨d + j, Nat.add_lt_add_left hj d⟩
      have hn : ¬ (d + j < d) := by omega
      simpa [joinUT, hi, hn] using hij
    · have hij := congrFun (congrFun h ⟨d + i, Nat.add_lt_add_left hi d⟩)
        ⟨d + j, Nat.add_lt_add_left hj d⟩
      have hni : ¬ (d + i < d) := by omega
      have hnj : ¬ (d + j < d) := by omega
      simpa [joinUT, hni, hnj] using hij
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem joinLT_eq_iff {d r : Nat} (L1 L2 : Mat d d) (B1 B2 : Mat r d) (R1 R2 : Mat r r) :
    joinLT L1 B1 R1 = joinLT L2 B2 R2 ↔ L1 = L2 ∧ B1 = B2 ∧ R1 = R2 := by
  simp only [joinLT]
  constructor
  · intro h
    have h' := congrArg transpose h
    rw [transpose_transpose, transpose_transpose, joinUT_eq_iff] at h'
    exact ⟨congrArg transpose h'.1, congrArg transpose h'.2.1, congrArg transpose h'.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem ut_eq_joinUT {d r : Nat} (U : Mat (d + r) (d + r)) (hU : IsUnitUpper U) :
    U = joinUT
      (fun i j => U ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d r)⟩)
      (fun i j => U ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
        ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩)
      (fun i j => U ⟨d + i.val, Nat.add_lt_add_left i.isLt d⟩
        ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hid : i < d
  · by_cases hjd : j < d
    · simp [joinUT, hid, hjd]
    · simp only [joinUT, hid, ↓reduceDIte, hjd]
      have heq : j = d + (j - d) := by omega
      congr 1; exact Fin.ext heq
  · by_cases hjd : j < d
    · simp only [joinUT, hid, ↓reduceDIte, hjd]
      exact (hU ⟨i, hi⟩ ⟨j, hj⟩).1 (by dsimp; omega)
    · simp only [joinUT, hid, ↓reduceDIte, hjd]
      have heqi : i = d + (i - d) := by omega
      have heqj : j = d + (j - d) := by omega
      congr 1 <;> exact Fin.ext (by dsimp; omega)

private theorem lt_eq_joinLT {d r : Nat} (L : Mat (d + r) (d + r)) (hL : IsUnitLower L) :
    ∃ (L11 : Mat d d) (L21 : Mat r d) (L22 : Mat r r),
      IsUnitLower L11 ∧ IsUnitLower L22 ∧ L = joinLT L11 L21 L22 := by
  have hUT : IsUnitUpper (transpose L) := hL
  let T1 : Mat d d := fun i j => transpose L ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d r)⟩
  let B1 : Mat d r := fun i j => transpose L ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
    ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
  let T2 : Mat r r := fun i j => transpose L ⟨d + i.val, Nat.add_lt_add_left i.isLt d⟩
    ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
  have hjoin := ut_eq_joinUT (transpose L) hUT
  have hparts := (isUnitUpper_joinUT T1 B1 T2).mp (hjoin ▸ hUT)
  refine ⟨transpose T1, transpose B1, transpose T2, ?_, ?_, ?_⟩
  · rw [IsUnitLower, transpose_transpose]; exact hparts.1
  · rw [IsUnitLower, transpose_transpose]; exact hparts.2
  · have htr := congrArg transpose hjoin
    simpa [joinLT, transpose_transpose] using htr

private theorem sumList_allUT_block {d r : Nat} (f : Mat (d + r) (d + r) → Nat) :
    sumList (allUT (d + r)) f =
    sumList (allUT d) (fun T2 => sumList (allMats d r) (fun B =>
      sumList (allUT r) (fun U22 => f (joinUT T2 B U22)))) := by
  let triples := (allUT d).flatMap (fun T2 => (allMats d r).flatMap (fun B =>
    (allUT r).map (fun U22 => (T2, B, U22))))
  have hndT : triples.Nodup := by
    apply nodup_flatMap_disj _ (nodup_allUT d)
    · intro T2 _
      apply nodup_flatMap_disj _ (nodup_allMats d r)
      · intro B _
        exact nodup_map_inj (fun U22 => (T2, B, U22)) (nodup_allUT r) fun _ _ _ _ h =>
          (Prod.mk.inj (Prod.mk.inj h).2).2
      · intro B1 _ B2 _ hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨U1, _, rfl⟩
        rcases hz2 with ⟨U2, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro T1 _ T2 _ hne z hz1 hz2
      rw [List.mem_flatMap] at hz1 hz2
      rcases hz1 with ⟨B1, _, h1⟩
      rcases List.mem_map.mp h1 with ⟨U1, _, rfl⟩
      rcases hz2 with ⟨B2, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨U2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hsumT : sumList triples (fun t => f (joinUT t.1 t.2.1 t.2.2)) =
      sumList (allUT d) (fun T2 => sumList (allMats d r) (fun B =>
        sumList (allUT r) (fun U22 => f (joinUT T2 B U22)))) := by
    dsimp only [triples]
    rw [sumList_flatMap]
    apply sumList_congr; intro T2 _
    rw [sumList_flatMap]
    apply sumList_congr; intro B _
    rw [sumList_map]
  rw [← hsumT]
  symm
  apply sumList_bij triples (allUT (d + r)) (fun t => joinUT t.1 t.2.1 t.2.2) f hndT (nodup_allUT (d + r))
  · intro t ht
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨T2, hT2, ht⟩
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨B, _, ht⟩
    rw [List.mem_map] at ht
    rcases ht with ⟨U22, hU22, rfl⟩
    exact (mem_allUT (d + r) _).mpr ((isUnitUpper_joinUT T2 B U22).mpr
      ⟨(mem_allUT d T2).mp hT2, (mem_allUT r U22).mp hU22⟩)
  · intro U hU
    have hUT := (mem_allUT (d + r) U).mp hU
    let T2 : Mat d d := fun i j => U ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d r)⟩
    let B : Mat d r := fun i j => U ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
      ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
    let U22 : Mat r r := fun i j => U ⟨d + i.val, Nat.add_lt_add_left i.isLt d⟩
      ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
    have hsub := (isUnitUpper_joinUT T2 B U22).mp (ut_eq_joinUT U hUT ▸ hUT)
    refine ⟨(T2, B, U22), ?_, (ut_eq_joinUT U hUT).symm⟩
    rw [List.mem_flatMap]
    refine ⟨T2, (mem_allUT d T2).mpr hsub.1, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨B, mem_allMats d r B, ?_⟩
    rw [List.mem_map]
    exact ⟨U22, (mem_allUT r U22).mpr hsub.2, rfl⟩
  · intro t1 _ t2 _ heq
    have h := (joinUT_eq_iff t1.1 t2.1 t1.2.1 t2.2.1 t1.2.2 t2.2.2).mp heq
    rcases t1 with ⟨_, _, _⟩; rcases t2 with ⟨_, _, _⟩
    simp only [Prod.mk.injEq]
    exact ⟨h.1, h.2.1, h.2.2⟩

private theorem sumList_allLT_block {d r : Nat} (f : Mat (d + r) (d + r) → Nat) :
    sumList (allLT (d + r)) f =
    sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
      sumList (allLT r) (fun L22 => f (joinLT L11 L21 L22)))) := by
  rw [allLT, sumList_map, sumList_allUT_block]
  rw [allLT, sumList_map]
  apply sumList_congr; intro T1 _
  have hB : sumList (allMats d r) (fun B => sumList (allUT r) (fun T2 =>
      f (transpose (joinUT T1 B T2)))) =
      sumList (allMats r d) (fun L21 => sumList (allUT r) (fun T2 =>
        f (transpose (joinUT T1 (transpose L21) T2)))) := by
    symm
    apply sumList_bij (allMats r d) (allMats d r) transpose
      (fun B => sumList (allUT r) (fun T2 => f (transpose (joinUT T1 B T2))))
      (nodup_allMats r d) (nodup_allMats d r)
    · intro L _; exact mem_allMats d r _
    · intro B _; exact ⟨transpose B, mem_allMats r d _, rfl⟩
    · intro A1 _ A2 _ h; exact congrArg transpose h
  rw [hB]
  apply sumList_congr; intro L21 _
  rw [allLT, sumList_map]
  apply sumList_congr; intro T2 _
  simp only [joinLT, transpose_transpose]

private theorem topRows_joinUT_joinLT {d r : Nat}
    (T2 : Mat d d) (B : Mat d r) (U22 : Mat r r)
    (L11 : Mat d d) (L21 : Mat r d) (L22 : Mat r r) :
    topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22)) =
    hcatMat (matAdd (matMul T2 L11) (matMul B L21)) (matMul B L22) := by
  rw [topRows_mul, topRows_joinUT]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  change foldXor (d + r) (fun t => if ht : t < d + r then
    hcatMat T2 B ⟨i, hi⟩ ⟨t, ht⟩ && joinLT L11 L21 L22 ⟨t, ht⟩ ⟨j, hj⟩ else false) = _
  rw [foldXor_add]
  by_cases hjd : j < d
  · simp only [hcatMat, hcatVec, matAdd, hjd, ↓reduceDIte]
    congr 1
    · apply foldXor_congr; intro t ht
      have htd : t < d + r := Nat.lt_of_lt_of_le ht (Nat.le_add_right d r)
      simp [htd, ht, joinLT, transpose, joinUT, hjd]
    · apply foldXor_congr; intro t ht
      have htd : d + t < d + r := Nat.add_lt_add_left ht d
      have hn : ¬ (d + t < d) := by omega
      simp only [htd, ↓reduceDIte, hn, joinLT, transpose, joinUT, hjd]
      have heq1 : (⟨d + t - d, by omega⟩ : Fin r) = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
      rw [heq1]; simp only [ht, ↓reduceDIte]
  · simp only [hcatMat, hcatVec, hjd, ↓reduceDIte]
    have h0 : foldXor d (fun t => if h : t < d + r then
        (if h_1 : t < d then T2 ⟨i, hi⟩ ⟨t, h_1⟩ else B ⟨i, hi⟩ ⟨t - d, by omega⟩) &&
          joinLT L11 L21 L22 ⟨t, h⟩ ⟨j, hj⟩ else false) = false := by
      rw [foldXor_congr (g := fun _ => false) (fun t ht => by
        have htd : t < d + r := Nat.lt_of_lt_of_le ht (Nat.le_add_right d r)
        simp [htd, joinLT, transpose, joinUT, hjd, ht])]
      exact foldXor_false d
    rw [h0, bool_false_xor]
    apply foldXor_congr; intro t ht
    have htd : d + t < d + r := Nat.add_lt_add_left ht d
    have hn : ¬ (d + t < d) := by omega
    simp only [htd, ↓reduceDIte, hn, joinLT, transpose, joinUT, hjd]
    have heq1 : (⟨d + t - d, by omega⟩ : Fin r) = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
    rw [heq1]; simp only [ht, ↓reduceDIte]

private theorem topRows_joinUT_joinLT_factor {d r : Nat}
    (T2 : Mat d d) (hT2 : IsUnitUpper T2) (B : Mat d r) (U22 : Mat r r)
    (L11 : Mat d d) (L21 : Mat r d) (L22 : Mat r r) :
    let Z := matMul (invUT T2) B
    topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22)) =
    matMul T2 (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) := by
  intro Z
  rw [topRows_joinUT_joinLT, matMul_hcat_left, matMul_add_right,
    ← matMul_assoc T2 Z L21, ← matMul_assoc T2 Z L22]
  have hTZ : matMul T2 Z = B := by
    dsimp only [Z]
    rw [← matMul_assoc, mul_invUT T2 hT2, matMul_id_left]
  rw [hTZ]

/-! ## Section 4: `allFullRank`, `GL(d, F_2)`, `Gr(d, m)`, and Unconditional Full Rank -/

private def inRowSpanB {r c : Nat} (A : Mat r c) (v : Vec c) : Bool :=
  (allVecs r).any (fun x => decide (vecMulMat x A = v))

private theorem inRowSpanB_iff {r c : Nat} (A : Mat r c) (v : Vec c) :
    inRowSpanB A v = true ↔ InRowSpan A v := by
  unfold inRowSpanB InRowSpan
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hx⟩; exact ⟨x, of_decide_eq_true hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, mem_allVecs r x, decide_eq_true_eq.mpr hx⟩

private theorem fullRank_snocRow_iff {r c : Nat} (A : Mat r c) (v : Vec c) :
    FullRank (snocRow A v) ↔ FullRank A ∧ ¬ InRowSpan A v := by
  constructor
  · intro h
    constructor
    · intro x hx
      let y : Vec (r + 1) := snocVec x false
      have hy : vecMulMat y (snocRow A v) = vecZero c := by
        funext j
        change foldXor (r + 1) (fun i => if hi : i < r + 1 then
          snocVec x false ⟨i, hi⟩ && snocRow A v ⟨i, hi⟩ j else false) = false
        simp only [foldXor]
        have hl : snocVec x false ⟨r, Nat.lt_succ_self r⟩ = false := by simp [snocVec]
        simp only [Nat.lt_succ_self r, ↓reduceDIte, hl, Bool.false_and, bool_xor_false]
        have hc : foldXor r (fun i => if hi : i < r + 1 then
            snocVec x false ⟨i, hi⟩ && snocRow A v ⟨i, hi⟩ j else false) = vecMulMat x A j := by
          apply foldXor_congr; intro i hi
          simp [hi, Nat.lt_succ_of_lt hi, snocVec, snocRow]
        rw [hc]; exact congrFun hx j
      have hy0 := h y hy
      funext ⟨i, hi⟩
      simpa [y, snocVec, hi, vecZero] using congrFun hy0 ⟨i, Nat.lt_succ_of_lt hi⟩
    · rintro ⟨x, hx⟩
      let y : Vec (r + 1) := snocVec x true
      have hy : vecMulMat y (snocRow A v) = vecZero c := by
        funext j
        change foldXor (r + 1) (fun i => if hi : i < r + 1 then
          snocVec x true ⟨i, hi⟩ && snocRow A v ⟨i, hi⟩ j else false) = false
        simp only [foldXor]
        have hl1 : snocVec x true ⟨r, Nat.lt_succ_self r⟩ = true := by simp [snocVec]
        have hl2 : snocRow A v ⟨r, Nat.lt_succ_self r⟩ j = v j := by simp [snocRow]
        simp only [Nat.lt_succ_self r, ↓reduceDIte, hl1, hl2, Bool.true_and]
        have hc : foldXor r (fun i => if hi : i < r + 1 then
            snocVec x true ⟨i, hi⟩ && snocRow A v ⟨i, hi⟩ j else false) = vecMulMat x A j := by
          apply foldXor_congr; intro i hi
          simp [hi, Nat.lt_succ_of_lt hi, snocVec, snocRow]
        rw [hc, hx, bool_xor_self]
      have hy0 := h y hy
      have hlast := congrFun hy0 ⟨r, Nat.lt_succ_self r⟩
      simp [y, snocVec, vecZero] at hlast
  · rintro ⟨hA, hnot⟩ y hy
    let x : Vec r := fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let b : Bool := y ⟨r, Nat.lt_succ_self r⟩
    have hyj : ∀ j, xor (vecMulMat x A j) (b && v j) = false := by
      intro j
      have h0 := congrFun hy j
      change foldXor (r + 1) (fun i => if hi : i < r + 1 then y ⟨i, hi⟩ && snocRow A v ⟨i, hi⟩ j else false) = false at h0
      simp only [foldXor] at h0
      have hl2 : snocRow A v ⟨r, Nat.lt_succ_self r⟩ j = v j := by simp [snocRow]
      simp only [Nat.lt_succ_self r, ↓reduceDIte, hl2] at h0
      have hc : foldXor r (fun i => if hi : i < r + 1 then y ⟨i, hi⟩ && snocRow A v ⟨i, hi⟩ j else false) =
          vecMulMat x A j := by
        apply foldXor_congr; intro i hi
        simp [hi, Nat.lt_succ_of_lt hi, x, snocRow]
      rw [hc] at h0
      exact h0
    cases hb : b
    · have hx : vecMulMat x A = vecZero c := by
        funext j; have h1 := hyj j; simp [hb] at h1; exact h1
      have hx0 := hA x hx
      funext ⟨i, hi⟩
      by_cases hir : i < r
      · simpa [vecZero] using congrFun hx0 ⟨i, hir⟩
      · have heq : i = r := by omega
        subst heq; exact hb
    · exfalso; apply hnot; refine ⟨x, funext fun j => ?_⟩
      have h1 := hyj j; simp [hb] at h1; exact h1

def fullRankCount : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, m => fullRankCount d m * (2 ^ m - 2 ^ d)

private def allFullRank : (d m : Nat) → List (Mat d m)
  | 0, _ => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | d + 1, m => (allFullRank d m).flatMap (fun A =>
      ((allVecs m).filter (fun v => !inRowSpanB A v)).map (snocRow A))

private theorem mem_allFullRank : ∀ (d m : Nat) (A : Mat d m), A ∈ allFullRank d m ↔ FullRank A
  | 0, _, A => by
      have h0 : A = (fun i => absurd i.isLt (Nat.not_lt_zero _)) :=
        funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      subst h0
      simp [allFullRank, FullRank]
      intro x _; funext i; exact absurd i.isLt (Nat.not_lt_zero _)
  | d + 1, m, M => by
      constructor
      · intro h
        rw [allFullRank, List.mem_flatMap] at h
        rcases h with ⟨A, hA, hv⟩
        rw [List.mem_map] at hv
        rcases hv with ⟨v, hv, rfl⟩
        have hvm := List.mem_filter.mp hv
        have hnot : ¬ InRowSpan A v := by
          rw [← inRowSpanB_iff]
          simp only [Bool.not_eq_true'] at hvm
          intro e; rw [e] at hvm; cases hvm.2
        exact (fullRank_snocRow_iff A v).mpr ⟨(mem_allFullRank d m A).mp hA, hnot⟩
      · intro hM
        let A : Mat d m := fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let v : Vec m := M ⟨d, Nat.lt_succ_self d⟩
        have hM' : M = snocRow A v := mat_eq_snocRow M
        have hparts := (fullRank_snocRow_iff A v).mp (hM' ▸ hM)
        rw [hM', allFullRank, List.mem_flatMap]
        refine ⟨A, (mem_allFullRank d m A).mpr hparts.1, ?_⟩
        rw [List.mem_map]
        refine ⟨v, List.mem_filter.mpr ⟨mem_allVecs m v, ?_⟩, rfl⟩
        cases hb : inRowSpanB A v
        · rfl
        · exact absurd ((inRowSpanB_iff A v).mp hb) hparts.2

private theorem nodup_allFullRank (d m : Nat) : (allFullRank d m).Nodup := by
  induction d with
  | zero => simp [allFullRank]
  | succ d ih =>
      apply nodup_flatMap_disj _ ih
      · intro A _
        exact nodup_map_inj (snocRow A) (nodup_filter _ (nodup_allVecs m))
          fun _ _ _ _ h => ((snocRow_eq_iff A A _ _).mp h).2
      · intro A1 _ A2 _ hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨v1, _, rfl⟩
        rcases hz2 with ⟨v2, _, h⟩
        exact hne ((snocRow_eq_iff A1 A2 v1 v2).mp h.symm).1

private theorem length_filter_inRowSpan {d m : Nat} (A : Mat d m) (hA : FullRank A) :
    ((allVecs m).filter (fun v => inRowSpanB A v)).length = 2 ^ d := by
  rw [← length_allVecs d]
  symm
  apply length_bij (allVecs d) ((allVecs m).filter (fun v => inRowSpanB A v))
    (fun x => vecMulMat x A) (nodup_allVecs d) (nodup_filter _ (nodup_allVecs m))
  · intro x _; exact List.mem_filter.mpr ⟨mem_allVecs m _, (inRowSpanB_iff A _).mpr ⟨x, rfl⟩⟩
  · intro v hv
    have hsp := (inRowSpanB_iff A v).mp (List.mem_filter.mp hv).2
    rcases hsp with ⟨x, hx⟩
    exact ⟨x, mem_allVecs d x, hx⟩
  · intro x1 _ x2 _ heq
    have h0 : vecMulMat (vecAdd x1 x2) A = vecZero m := by
      rw [vecMulMat_add_left, heq, vecAdd_self]
    have hd := hA (vecAdd x1 x2) h0
    funext i
    have hi := congrFun hd i
    simpa [vecAdd, vecZero, bool_xor_eq_false_iff] using hi

private theorem length_allFullRank (d m : Nat) : (allFullRank d m).length = fullRankCount d m := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [allFullRank, fullRankCount, ← ih]
      apply length_flatMap_const (allFullRank d m) _ (2 ^ m - 2 ^ d)
      intro A hA
      rw [List.length_map]
      have hA' : FullRank A := (mem_allFullRank d m A).mp hA
      have hsp := length_filter_inRowSpan A hA'
      have htot := length_filter_split (allVecs m) (fun v => inRowSpanB A v)
      rw [length_allVecs, hsp] at htot
      omega

private theorem fullRank_gl_left_inv {d : Nat} (G : Mat d d) (hG : FullRank G) :
    ∃ L : Mat d d, matMul L G = idMat d ∧ matMul G L = idMat d := by
  rcases fullRank_right_inv d d G hG with ⟨R, hGR⟩
  have hsurj : ∀ y : Vec d, ∃ x : Vec d, vecMulMat x G = y := by
    intro y
    refine (pigeonhole_bij_endo (allVecs d) (fun x => vecMulMat x G) (nodup_allVecs d)
      (fun _ _ => mem_allVecs d _) ?_ y (mem_allVecs d y)).imp fun x hx => hx.2
    intro x1 _ x2 _ heq
    have h0 : vecMulMat (vecAdd x1 x2) G = vecZero d := by
      rw [vecMulMat_add_left, heq, vecAdd_self]
    have hd := hG (vecAdd x1 x2) h0
    funext i
    simpa [vecAdd, vecZero, bool_xor_eq_false_iff] using congrFun hd i
  have hL : ∃ L : Mat d d, matMul L G = idMat d := by
    have hex : ∀ i : Fin d, ∃ r : Vec d, vecMulMat r G = basisVec d i.val :=
      fun i => hsurj (basisVec d i.val)
    let L : Mat d d := fun i => Classical.choose (hex i)
    refine ⟨L, funext fun i => funext fun j => ?_⟩
    have hrow := Classical.choose_spec (hex i)
    change vecMulMat (L i) G j = idMat d i j
    rw [hrow]
    simp [basisVec, idMat, eq_comm]
  rcases hL with ⟨L, hLG⟩
  have hLR : L = R := by
    calc L = matMul L (idMat d) := (matMul_id_right L).symm
      _ = matMul L (matMul G R) := by rw [hGR]
      _ = matMul (matMul L G) R := (matMul_assoc L G R).symm
      _ = matMul (idMat d) R := by rw [hLG]
      _ = R := matMul_id_left R
  exact ⟨R, hLR ▸ hLG, hGR⟩

private theorem fullRank_mul_gl {d m : Nat} (G : Mat d d) (A : Mat d m)
    (hG : FullRank G) (hA : FullRank A) : FullRank (matMul G A) := by
  rcases fullRank_gl_left_inv G hG with ⟨L, _, hGL⟩
  exact fullRank_mul_left_inv G L A hGL hA

private theorem sameRowSpan_iff_gl {d m : Nat} (A B : Mat d m)
    (_hA : FullRank A) (hB : FullRank B) :
    SameRowSpan A B ↔ ∃ G : Mat d d, FullRank G ∧ matMul G A = B := by
  constructor
  · intro hAB
    have hrow : ∀ i : Fin d, ∃ g : Vec d, vecMulMat g A = B i :=
      fun i => (hAB (B i)).mpr ⟨basisVec d i.val, vecMulMat_basis i B⟩
    let G : Mat d d := fun i => Classical.choose (hrow i)
    have hGA : matMul G A = B := by
      funext i j
      exact congrFun (Classical.choose_spec (hrow i)) j
    have hG : FullRank G := by
      intro x hx
      have h0 : vecMulMat x B = vecZero m := by
        rw [← hGA, ← vecMulMat_assoc, hx, vecMulMat_zero_left]
      exact hB x h0
    exact ⟨G, hG, hGA⟩
  · rintro ⟨G, hG, rfl⟩
    rcases fullRank_gl_left_inv G hG with ⟨L, hLG, _⟩
    intro v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨vecMulMat x L, ?_⟩
      rw [vecMulMat_assoc, ← matMul_assoc, hLG, matMul_id_left]
    · rintro ⟨x, rfl⟩
      exact ⟨vecMulMat x G, vecMulMat_assoc x G A⟩

private theorem sameRowSpan_refl {r c : Nat} (A : Mat r c) : SameRowSpan A A :=
  fun _ => Iff.rfl

private theorem sameRowSpan_symm {r1 r2 c : Nat} {A : Mat r1 c} {B : Mat r2 c}
    (h : SameRowSpan A B) : SameRowSpan B A :=
  fun v => (h v).symm

private theorem sameRowSpan_trans {r1 r2 r3 c : Nat} {A : Mat r1 c} {B : Mat r2 c} {C : Mat r3 c}
    (h1 : SameRowSpan A B) (h2 : SameRowSpan B C) : SameRowSpan A C :=
  fun v => Iff.trans (h1 v) (h2 v)

private theorem sameRowSpan_mul_right_inv {d m : Nat} {A B : Mat d m} (U V : Mat m m)
    (hUV : matMul U V = idMat m) (_hVU : matMul V U = idMat m) :
    SameRowSpan (matMul A U) (matMul B U) ↔ SameRowSpan A B := by
  constructor
  · intro h v
    constructor
    · rintro ⟨x, rfl⟩
      rcases (h (vecMulMat x (matMul A U))).mp ⟨x, rfl⟩ with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have h' := congrArg (fun w => vecMulMat w V) hy
      simpa [vecMulMat_assoc, matMul_assoc, hUV, matMul_id_right] using h'
    · rintro ⟨x, rfl⟩
      rcases (h (vecMulMat x (matMul B U))).mpr ⟨x, rfl⟩ with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have h' := congrArg (fun w => vecMulMat w V) hy
      simpa [vecMulMat_assoc, matMul_assoc, hUV, matMul_id_right] using h'
  · intro h v
    constructor
    · rintro ⟨x, rfl⟩
      rcases (h (vecMulMat x A)).mp ⟨x, rfl⟩ with ⟨y, hy⟩
      exact ⟨y, by rw [← vecMulMat_assoc, hy, vecMulMat_assoc]⟩
    · rintro ⟨x, rfl⟩
      rcases (h (vecMulMat x B)).mpr ⟨x, rfl⟩ with ⟨y, hy⟩
      exact ⟨y, by rw [← vecMulMat_assoc, hy, vecMulMat_assoc]⟩

private def sameRowSpanB {d m : Nat} (A B : Mat d m) : Bool :=
  (allVecs d).all (fun x => inRowSpanB B (vecMulMat x A)) &&
  (allVecs d).all (fun x => inRowSpanB A (vecMulMat x B))

private theorem sameRowSpanB_iff {d m : Nat} (A B : Mat d m) :
    sameRowSpanB A B = true ↔ SameRowSpan A B := by
  unfold sameRowSpanB
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro ⟨h1, h2⟩ v
    constructor
    · rintro ⟨x, rfl⟩
      exact (inRowSpanB_iff B _).mp (h1 x (mem_allVecs d x))
    · rintro ⟨x, rfl⟩
      exact (inRowSpanB_iff A _).mp (h2 x (mem_allVecs d x))
  · intro h
    constructor
    · intro x _; exact (inRowSpanB_iff B _).mpr ((h (vecMulMat x A)).mp ⟨x, rfl⟩)
    · intro x _; exact (inRowSpanB_iff A _).mpr ((h (vecMulMat x B)).mpr ⟨x, rfl⟩)

private def dedupEquiv {α : Type} (eqB : α → α → Bool) : List α → List α
  | [] => []
  | a :: rest =>
      let recs := dedupEquiv eqB rest
      if recs.any (eqB a) then recs else a :: recs

def grReps (d m : Nat) : List (Mat d m) :=
  dedupEquiv sameRowSpanB (allFullRank d m)

private theorem mem_dedupEquiv_sub {α : Type} (eqB : α → α → Bool) (xs : List α) :
    ∀ z ∈ dedupEquiv eqB xs, z ∈ xs := by
  induction xs with
  | nil => intro z hz; cases hz
  | cons a rest ih =>
      intro z hz
      simp only [dedupEquiv] at hz
      split at hz
      · exact .tail _ (ih z hz)
      · rcases List.mem_cons.mp hz with rfl | hr
        · exact .head _
        · exact .tail _ (ih z hr)

private theorem nodup_dedupEquiv {α : Type} (eqB : α → α → Bool) (xs : List α) (hnd : xs.Nodup) :
    (dedupEquiv eqB xs).Nodup := by
  induction xs with
  | nil => simp [dedupEquiv]
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [dedupEquiv]
      split
      · exact ih hnd.2
      · rw [List.nodup_cons]
        exact ⟨fun hm => hnd.1 (mem_dedupEquiv_sub eqB rest a hm), ih hnd.2⟩

private theorem dedupEquiv_covers {α : Type} (eqB : α → α → Bool) (xs : List α)
    (hrefl : ∀ x, eqB x x = true) :
    ∀ x ∈ xs, ∃ r ∈ dedupEquiv eqB xs, eqB x r = true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
      intro x hx
      simp only [dedupEquiv]
      rcases List.mem_cons.mp hx with rfl | hxr
      · by_cases hany : (dedupEquiv eqB rest).any (eqB x) = true
        · simp only [hany, ↓reduceIte]
          rw [List.any_eq_true] at hany
          exact hany
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]
          exact ⟨x, .head _, hrefl x⟩
      · rcases ih x hxr with ⟨r, hr, heq⟩
        split
        · exact ⟨r, hr, heq⟩
        · exact ⟨r, .tail _ hr, heq⟩

private theorem dedupEquiv_pairwise {α : Type} (eqB : α → α → Bool) (xs : List α)
    (hsymm : ∀ x y, eqB x y = true → eqB y x = true) :
    ∀ x ∈ dedupEquiv eqB xs, ∀ y ∈ dedupEquiv eqB xs, x ≠ y → eqB x y = false := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
      simp only [dedupEquiv]
      by_cases hany : (dedupEquiv eqB rest).any (eqB a) = true
      · simp only [hany, ↓reduceIte]
        exact ih
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        intro x hx y hy hne
        rcases List.mem_cons.mp hx with rfl | hxr
        · rcases List.mem_cons.mp hy with rfl | hyr
          · exact absurd rfl hne
          · cases hb : eqB x y
            · rfl
            · exfalso; apply hany; rw [List.any_eq_true]; exact ⟨y, hyr, hb⟩
        · rcases List.mem_cons.mp hy with rfl | hyr
          · cases hb : eqB x y
            · rfl
            · exfalso; apply hany; rw [List.any_eq_true]; exact ⟨x, hxr, hsymm x y hb⟩
          · exact ih x hxr y hyr hne

private theorem grReps_nodup (d m : Nat) : (grReps d m).Nodup :=
  nodup_dedupEquiv sameRowSpanB (allFullRank d m) (nodup_allFullRank d m)

private theorem grReps_fullRank {d m : Nat} {R : Mat d m} (hR : R ∈ grReps d m) : FullRank R :=
  (mem_allFullRank d m R).mp (mem_dedupEquiv_sub sameRowSpanB (allFullRank d m) R hR)

private theorem grReps_unique_rep {d m : Nat} {A : Mat d m} (hA : FullRank A) :
    ∃ R ∈ grReps d m, SameRowSpan A R ∧ ∀ R' ∈ grReps d m, SameRowSpan A R' → R' = R := by
  have hcov := dedupEquiv_covers sameRowSpanB (allFullRank d m)
    (fun X => (sameRowSpanB_iff X X).mpr (sameRowSpan_refl X)) A ((mem_allFullRank d m A).mpr hA)
  rcases hcov with ⟨R, hR, heq⟩
  refine ⟨R, hR, (sameRowSpanB_iff A R).mp heq, fun R' hR' heq' => ?_⟩
  by_cases hne : R' = R
  · exact hne
  · exfalso
    have hpw := dedupEquiv_pairwise sameRowSpanB (allFullRank d m)
      (fun X Y h => (sameRowSpanB_iff Y X).mpr (sameRowSpan_symm ((sameRowSpanB_iff X Y).mp h)))
      R' hR' R hR hne
    have htr := (sameRowSpanB_iff R' R).mpr (sameRowSpan_trans (sameRowSpan_symm heq') ((sameRowSpanB_iff A R).mp heq))
    rw [htr] at hpw
    cases hpw

private theorem grReps_card_rel (d m : Nat) :
    (allFullRank d m).length = (grReps d m).length * (allFullRank d d).length := by
  let fiber := fun R : Mat d m => (allFullRank d d).map (fun G => matMul G R)
  have hndF : ∀ R ∈ grReps d m, (fiber R).Nodup := by
    intro R hR
    have hRF := grReps_fullRank hR
    apply nodup_map_inj (fun G => matMul G R) (nodup_allFullRank d d)
    intro G1 _ G2 _ heq
    have h0 : matMul (matAdd G1 G2) R = matZero d m := by
      rw [matMul_add_left, heq, matAdd_self]
    funext i
    have hx : vecMulMat (matAdd G1 G2 i) R = vecZero m := by
      funext j; exact congrFun (congrFun h0 i) j
    have hrow := hRF _ hx
    funext j
    simpa [matAdd, vecZero, bool_xor_eq_false_iff] using congrFun hrow j
  have hdisj : ∀ R1 ∈ grReps d m, ∀ R2 ∈ grReps d m, R1 ≠ R2 →
      ∀ A, A ∈ fiber R1 → A ∈ fiber R2 → False := by
    intro R1 hR1 R2 hR2 hne A h1 h2
    rcases List.mem_map.mp h1 with ⟨G1, hG1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨G2, hG2, heq⟩
    have hRF1 := grReps_fullRank hR1
    have hRF2 := grReps_fullRank hR2
    have hGF1 := (mem_allFullRank d d G1).mp hG1
    have hGF2 := (mem_allFullRank d d G2).mp hG2
    have hAF : FullRank (matMul G1 R1) := fullRank_mul_gl G1 R1 hGF1 hRF1
    have hs1 : SameRowSpan (matMul G1 R1) R1 :=
      sameRowSpan_symm ((sameRowSpan_iff_gl R1 (matMul G1 R1) hRF1 hAF).mpr ⟨G1, hGF1, rfl⟩)
    have hs2 : SameRowSpan (matMul G1 R1) R2 :=
      sameRowSpan_symm ((sameRowSpan_iff_gl R2 (matMul G1 R1) hRF2 hAF).mpr ⟨G2, hGF2, heq⟩)
    rcases grReps_unique_rep hAF with ⟨R0, _, _, huniq⟩
    have e1 := huniq R1 hR1 hs1
    have e2 := huniq R2 hR2 hs2
    exact hne (e1.trans e2.symm)
  have hflat : ((grReps d m).flatMap fiber).Nodup :=
    nodup_flatMap_disj fiber (grReps_nodup d m) hndF hdisj
  have hlen : ((grReps d m).flatMap fiber).length = (grReps d m).length * (allFullRank d d).length := by
    apply length_flatMap_const (grReps d m) fiber (allFullRank d d).length
    intro R _; simp [fiber, List.length_map]
  rw [← hlen]
  apply length_bij (allFullRank d m) ((grReps d m).flatMap fiber) id (nodup_allFullRank d m) hflat
  · intro A hA
    have hAF := (mem_allFullRank d m A).mp hA
    rcases grReps_unique_rep hAF with ⟨R, hR, hAR, _⟩
    have hRF := grReps_fullRank hR
    rcases (sameRowSpan_iff_gl R A hRF hAF).mp (sameRowSpan_symm hAR) with ⟨G, hGF, rfl⟩
    rw [List.mem_flatMap]
    refine ⟨R, hR, List.mem_map.mpr ⟨G, (mem_allFullRank d d G).mpr hGF, rfl⟩⟩
  · intro A hA
    rw [List.mem_flatMap] at hA
    rcases hA with ⟨R, hR, hGA⟩
    rcases List.mem_map.mp hGA with ⟨G, hG, rfl⟩
    have hAF := fullRank_mul_gl G R ((mem_allFullRank d d G).mp hG) (grReps_fullRank hR)
    exact ⟨matMul G R, (mem_allFullRank d m _).mpr hAF, rfl⟩
  · intro x1 _ x2 _ h; exact h

/-- Unconditional full rank `rk(topRows d (U_2 * L * U_1)) = d` for all `d, r` (`m = d + r`),
`U_2, U_1 in UT_+(m)` and `L in LT_+(m)`. -/
theorem u2lu1_fullRank (d r : Nat) (U2 L U1 : Mat (d + r) (d + r))
    (hU2 : IsUnitUpper U2) (hL : IsUnitLower L) (hU1 : IsUnitUpper U1) :
    FullRank (topRows d r (matMul (matMul U2 L) U1)) := by
  rw [topRows_mul, topRows_mul]
  have hU1_inv : matMul U1 (invUT U1) = idMat (d + r) := mul_invUT U1 hU1
  have hL_inv : matMul L (invLT L) = idMat (d + r) := mul_invLT L hL
  apply fullRank_mul_right_inv _ U1 (invUT U1) _ hU1_inv
  apply fullRank_mul_right_inv _ L (invLT L) _ hL_inv
  have hjoin := ut_eq_joinUT U2 hU2
  let T2 : Mat d d := fun i j => U2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d r)⟩
  let B : Mat d r := fun i j => U2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
    ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
  have hT2 : IsUnitUpper T2 := fun i j =>
    hU2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d r)⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d r)⟩
  have htr : topRows d r U2 = hcatMat T2 B := by
    have htr0 := congrArg (topRows d r) hjoin
    rwa [topRows_joinUT] at htr0
  rw [htr]
  intro x hx
  have hxL : vecMulMat x T2 = vecZero d := by
    funext ⟨j, hj⟩
    have h0 := congrFun hx ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right d r)⟩
    have heq : foldXor d (fun i => if hi : i < d then x ⟨i, hi⟩ &&
        T2 ⟨i, hi⟩ ⟨j, hj⟩ else false) =
        vecMulMat x (hcatMat T2 B) ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_add_right d r)⟩ := by
      apply foldXor_congr; intro i hi; simp [hi, hj, hcatMat, hcatVec]
    change foldXor d _ = false
    rw [heq, h0]; rfl
  have h1 := congrArg (fun v => vecMulMat v (invUT T2)) hxL
  rw [vecMulMat_assoc, mul_invUT T2 hT2, vecMulMat_id, vecMulMat_zero_left] at h1
  exact h1

/-! ## Section 5: Analytic `U_2 L U_1` Grassmannian TV-Distance Upper Bound -/

private theorem triCount_add (a b : Nat) : triCount (a + b) = triCount a + triCount b + a * b := by
  induction b with
  | zero => simp [triCount]
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 from Nat.add_assoc a b 1, triCount, ih, triCount,
        Nat.mul_add, Nat.mul_one]
      omega

private theorem fullRankCount_le_pow (d m : Nat) : fullRankCount d m ≤ 2 ^ (d * m) := by
  induction d with
  | zero => simp [fullRankCount]
  | succ d ih =>
      rw [fullRankCount, show (d + 1) * m = d * m + m from by rw [Nat.add_mul, Nat.one_mul],
        Nat.pow_add]
      exact Nat.mul_le_mul ih (Nat.sub_le _ _)

private theorem ker_length_eq_pow {d r : Nat} (hle : d ≤ r) (Z : Mat d r) (hZ : FullRank Z) :
    ((allVecs r).filter (fun k => decide (matMulVec Z k = vecZero d))).length = 2 ^ (r - d) := by
  have h := (fullRank_kernel_fiber Z hZ (vecZero d)).2
  have hpow : 2 ^ r = 2 ^ (r - d) * 2 ^ d := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  rw [hpow] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) h

private theorem allMats_row_fiber_len {d r : Nat} (hle : d ≤ r) (Z : Mat d r) (hZ : FullRank Z) :
    ∀ (k : Nat) (M : Mat k d),
      ((allMats k r).filter (fun X => decide (matMul X (transpose Z) = M))).length =
      2 ^ (k * (r - d))
  | 0, M => by
      have h0 : M = (fun i => absurd i.isLt (Nat.not_lt_zero _)) :=
        funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      subst h0
      simp only [allMats, List.filter]
      have heq : decide (matMul (fun i => absurd i.isLt (Nat.not_lt_zero _)) (transpose Z) =
          (fun i => absurd i.isLt (Nat.not_lt_zero _))) = true :=
        decide_eq_true_eq.mpr (funext fun i => absurd i.isLt (Nat.not_lt_zero _))
      simp only [heq]; simp
  | k + 1, M => by
      let M' : Mat k d := fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let mLast : Vec d := M ⟨k, Nat.lt_succ_self k⟩
      have hM : M = snocRow M' mLast := mat_eq_snocRow M
      let f : Mat k r → List (Mat (k + 1) r) := fun X' =>
        ((allVecs r).filter (fun v => decide (matMulVec Z v = mLast))).map (snocRow X')
      let lhs := (allMats (k + 1) r).filter (fun X => decide (matMul X (transpose Z) = M))
      let rhs := ((allMats k r).filter (fun X' => decide (matMul X' (transpose Z) = M'))).flatMap f
      have hndL : lhs.Nodup := nodup_filter _ (nodup_allMats (k + 1) r)
      have hndR : rhs.Nodup := by
        apply nodup_flatMap_disj f (nodup_filter _ (nodup_allMats k r))
        · intro X' _
          exact nodup_map_inj (snocRow X') (nodup_filter _ (nodup_allVecs r))
            fun _ _ _ _ h => ((snocRow_eq_iff X' X' _ _).mp h).2
        · intro X1 _ X2 _ hne z hz1 hz2
          rw [List.mem_map] at hz1 hz2
          rcases hz1 with ⟨v1, _, rfl⟩
          rcases hz2 with ⟨v2, _, h⟩
          exact hne ((snocRow_eq_iff X1 X2 v1 v2).mp h.symm).1
      have hm_snoc : ∀ (X' : Mat k r) (v : Vec r),
          matMul (snocRow X' v) (transpose Z) = snocRow (matMul X' (transpose Z)) (matMulVec Z v) := by
        intro X' v
        funext ⟨i, hi⟩ j
        by_cases hik : i < k
        · change vecDot (snocRow X' v ⟨i, hi⟩) (fun t => transpose Z t j) = _
          simp only [snocRow, hik, ↓reduceDIte]
          rfl
        · have hiEq : i = k := by omega
          have hnk : ¬ (i < k) := hik
          change vecDot (snocRow X' v ⟨i, hi⟩) (fun t => transpose Z t j) = _
          simp only [snocRow, hnk, ↓reduceDIte]
          unfold vecDot matMulVec transpose
          apply foldXor_congr; intro t ht; simp [ht, Bool.and_comm]
      have hlen_eq : lhs.length = rhs.length := by
        apply length_bij lhs rhs id hndL hndR
        · intro X hX
          have hXm := List.mem_filter.mp hX
          have hMul := of_decide_eq_true hXm.2
          let X' : Mat k r := fun i => X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          let v : Vec r := X ⟨k, Nat.lt_succ_self k⟩
          have hXeq : X = snocRow X' v := mat_eq_snocRow X
          rw [hXeq, hm_snoc, hM, snocRow_eq_iff] at hMul
          rw [List.mem_flatMap]
          refine ⟨X', List.mem_filter.mpr ⟨mem_allMats k r X', decide_eq_true_eq.mpr hMul.1⟩, ?_⟩
          rw [List.mem_map]
          exact ⟨v, List.mem_filter.mpr ⟨mem_allVecs r v, decide_eq_true_eq.mpr hMul.2⟩, hXeq.symm⟩
        · intro X hX
          rw [List.mem_flatMap] at hX
          rcases hX with ⟨X', hX', hv⟩
          rw [List.mem_map] at hv
          rcases hv with ⟨v, hv, rfl⟩
          have hX'm := of_decide_eq_true (List.mem_filter.mp hX').2
          have hvm := of_decide_eq_true (List.mem_filter.mp hv).2
          refine ⟨snocRow X' v, List.mem_filter.mpr ⟨mem_allMats (k + 1) r _, decide_eq_true_eq.mpr ?_⟩, rfl⟩
          rw [hm_snoc, hX'm, hvm, ← hM]
        · intro x1 _ x2 _ h; exact h
      rw [hlen_eq]
      have hfibLen := (fullRank_kernel_fiber Z hZ mLast).1
      rw [ker_length_eq_pow hle Z hZ] at hfibLen
      rw [length_flatMap_const _ f (2 ^ (r - d)) (fun _ _ => by simp [f, List.length_map, hfibLen])]
      rw [allMats_row_fiber_len hle Z hZ k M', ← Nat.pow_add, Nat.add_mul, Nat.one_mul]

private theorem allMats_col_fiber_len {d r : Nat} (hle : d ≤ r) (Z : Mat d r) (hZ : FullRank Z)
    (Y : Mat d d) :
    ((allMats r d).filter (fun L21 => decide (matMul Z L21 = Y))).length = 2 ^ (d * (r - d)) := by
  let lhs := (allMats r d).filter (fun L21 => decide (matMul Z L21 = Y))
  let rhs := (allMats d r).filter (fun X => decide (matMul X (transpose Z) = transpose Y))
  have hndL : lhs.Nodup := nodup_filter _ (nodup_allMats r d)
  have hndR : rhs.Nodup := nodup_filter _ (nodup_allMats d r)
  have hlen : lhs.length = rhs.length := by
    apply length_bij lhs rhs transpose hndL hndR
    · intro L21 hL
      have hm := of_decide_eq_true (List.mem_filter.mp hL).2
      refine List.mem_filter.mpr ⟨mem_allMats d r _, decide_eq_true_eq.mpr ?_⟩
      rw [← transpose_mul, hm]
    · intro X hX
      have hm := of_decide_eq_true (List.mem_filter.mp hX).2
      refine ⟨transpose X, List.mem_filter.mpr ⟨mem_allMats r d _, decide_eq_true_eq.mpr ?_⟩, rfl⟩
      have ht := congrArg transpose hm
      rwa [transpose_mul, transpose_transpose, transpose_transpose] at ht
    · intro L1 _ L2 _ h; exact congrArg transpose h
  rw [hlen]
  exact allMats_row_fiber_len hle Z hZ d (transpose Y)

def u2lu1CondCount (d r : Nat) (U1 : Mat (d + r) (d + r)) (R : Mat d (d + r)) : Nat :=
  sumList (allUT (d + r)) (fun U2 =>
    sumList (allLT (d + r)) (fun L =>
      if sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R then 1 else 0))

def u2lu1SubspaceCount (d r : Nat) (R : Mat d (d + r)) : Nat :=
  sumList (allUT (d + r)) (fun U1 => u2lu1CondCount d r U1 R)

private theorem u2lu1CondCount_total (d r : Nat) (U1 : Mat (d + r) (d + r)) (hU1 : IsUnitUpper U1) :
    sumList (grReps d (d + r)) (u2lu1CondCount d r U1) =
    (allUT (d + r)).length * (allLT (d + r)).length := by
  unfold u2lu1CondCount
  rw [sumList_swap]
  have hswap : sumList (allUT (d + r)) (fun U2 =>
      sumList (grReps d (d + r)) (fun R => sumList (allLT (d + r)) (fun L =>
        if sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R then 1 else 0))) =
      sumList (allUT (d + r)) (fun U2 => sumList (allLT (d + r)) (fun L =>
        sumList (grReps d (d + r)) (fun R =>
          if sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R then 1 else 0))) := by
    apply sumList_congr; intro U2 _; exact sumList_swap _ _ _
  rw [hswap]
  have hEach : ∀ U2 ∈ allUT (d + r), ∀ L ∈ allLT (d + r),
      sumList (grReps d (d + r)) (fun R =>
        if sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R then 1 else 0) = 1 := by
    intro U2 hU2 L hL
    have hFR := u2lu1_fullRank d r U2 L U1 ((mem_allUT _ _).mp hU2) ((mem_allLT _ _).mp hL) hU1
    rcases grReps_unique_rep hFR with ⟨R0, hR0, hSR0, huniq⟩
    have hcongr : sumList (grReps d (d + r)) (fun R =>
        if sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R then 1 else 0) =
        sumList (grReps d (d + r)) (fun R => if R = R0 then 1 else 0) := by
      apply sumList_congr; intro R hR
      by_cases hRR0 : R = R0
      · subst hRR0
        have hb := (sameRowSpanB_iff _ R).mpr hSR0
        simp [hb]
      · have hne : ¬ SameRowSpan (topRows d r (matMul (matMul U2 L) U1)) R :=
          fun hc => hRR0 (huniq R hR hc)
        have hbf : sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R = false := by
          cases hb : sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R
          · rfl
          · exact absurd ((sameRowSpanB_iff _ _).mp hb) hne
        simp [hbf, hRR0]
    rw [hcongr]
    have hs1 := sumList_eraseDec R0 (grReps d (d + r)) (fun R => if R = R0 then 1 else 0) hR0
    have hz : sumList (eraseDec R0 (grReps d (d + r))) (fun R => if R = R0 then 1 else 0) = 0 := by
      have hnd := grReps_nodup d (d + r)
      have hc : sumList (eraseDec R0 (grReps d (d + r))) (fun R => if R = R0 then 1 else 0) =
          sumList (eraseDec R0 (grReps d (d + r))) (fun _ => 0) := by
        apply sumList_congr; intro R hRm
        have hne := mem_of_mem_eraseDec_ne hnd hRm
        simp [hne]
      rw [hc, sumList_const]; simp
    rw [hs1, hz]; simp
  calc sumList (allUT (d + r)) (fun U2 => sumList (allLT (d + r)) (fun L =>
        sumList (grReps d (d + r)) (fun R =>
          if sameRowSpanB (topRows d r (matMul (matMul U2 L) U1)) R then 1 else 0)))
    _ = sumList (allUT (d + r)) (fun _ => sumList (allLT (d + r)) (fun _ => 1)) := by
        apply sumList_congr; intro U2 hU2
        apply sumList_congr; intro L hL
        exact hEach U2 hU2 L hL
    _ = (allUT (d + r)).length * (allLT (d + r)).length := by
        rw [sumList_congr (allUT (d + r)) _ (fun _ => (allLT (d + r)).length) (fun _ _ => by simp [sumList_const])]
        rw [sumList_const]

private theorem u2lu1SubspaceCount_total (d r : Nat) :
    sumList (grReps d (d + r)) (u2lu1SubspaceCount d r) =
    (allUT (d + r)).length * ((allUT (d + r)).length * (allLT (d + r)).length) := by
  unfold u2lu1SubspaceCount
  rw [sumList_swap]
  rw [sumList_congr (allUT (d + r)) _ (fun _ => (allUT (d + r)).length * (allLT (d + r)).length)
    (fun U1 hU1 => u2lu1CondCount_total d r U1 ((mem_allUT _ _).mp hU1))]
  exact sumList_const _ _

private theorem u2lu1CondCount_tv_invariant (d r : Nat) (U1 : Mat (d + r) (d + r))
    (hU1 : IsUnitUpper U1) :
    tvSum (grReps d (d + r)) (u2lu1CondCount d r U1) (fun _ => 1)
      ((allUT (d + r)).length * (allLT (d + r)).length) (grReps d (d + r)).length =
    tvSum (grReps d (d + r)) (u2lu1CondCount d r (idMat (d + r))) (fun _ => 1)
      ((allUT (d + r)).length * (allLT (d + r)).length) (grReps d (d + r)).length := by
  have hUV : matMul U1 (invUT U1) = idMat (d + r) := mul_invUT U1 hU1
  have hVU : matMul (invUT U1) U1 = idMat (d + r) := (invUT_mul U1 hU1).1
  let fullB : Mat d (d + r) → Bool := fun R => (allFullRank d (d + r)).any (fun X => decide (X = R))
  let act : Mat d (d + r) → Mat d (d + r) := fun R =>
    if hR : fullB R = true then
      have hFR : FullRank R := by
        rcases List.any_eq_true.mp hR with ⟨X, hX, heq⟩
        rw [← of_decide_eq_true heq]
        exact (mem_allFullRank d (d + r) X).mp hX
      Classical.choose (grReps_unique_rep (fullRank_mul_right_inv R U1 (invUT U1) hFR hUV))
    else R
  have hact_mem : ∀ R ∈ grReps d (d + r), act R ∈ grReps d (d + r) := by
    intro R hR
    have hRF := grReps_fullRank hR
    have hfb : fullB R = true := List.any_eq_true.mpr ⟨R, (mem_allFullRank d (d + r) R).mpr hRF, decide_eq_true rfl⟩
    simp only [act, hfb, ↓reduceDIte]
    exact (Classical.choose_spec (grReps_unique_rep (fullRank_mul_right_inv R U1 (invUT U1) hRF hUV))).1
  have hact_span : ∀ R ∈ grReps d (d + r), SameRowSpan (matMul R U1) (act R) := by
    intro R hR
    have hRF := grReps_fullRank hR
    have hfb : fullB R = true := List.any_eq_true.mpr ⟨R, (mem_allFullRank d (d + r) R).mpr hRF, decide_eq_true rfl⟩
    simp only [act, hfb, ↓reduceDIte]
    exact (Classical.choose_spec (grReps_unique_rep (fullRank_mul_right_inv R U1 (invUT U1) hRF hUV))).2.1
  have hact_inj : ∀ R1 ∈ grReps d (d + r), ∀ R2 ∈ grReps d (d + r), act R1 = act R2 → R1 = R2 := by
    intro R1 hR1 R2 hR2 heq
    have hs1 := hact_span R1 hR1
    have hs2 := hact_span R2 hR2
    rw [heq] at hs1
    have hmul : SameRowSpan (matMul R1 U1) (matMul R2 U1) := sameRowSpan_trans hs1 (sameRowSpan_symm hs2)
    have h12 : SameRowSpan R1 R2 := (sameRowSpan_mul_right_inv U1 (invUT U1) hUV hVU).mp hmul
    rcases grReps_unique_rep (grReps_fullRank hR1) with ⟨R0, _, _, huniq⟩
    have e1 := huniq R1 hR1 (sameRowSpan_refl R1)
    have e2 := huniq R2 hR2 h12
    exact e1.trans e2.symm
  have hcnt : ∀ R ∈ grReps d (d + r),
      u2lu1CondCount d r U1 (act R) = u2lu1CondCount d r (idMat (d + r)) R := by
    intro R hR
    unfold u2lu1CondCount
    apply sumList_congr; intro U2 _
    apply sumList_congr; intro L _
    have hEq1 : topRows d r (matMul (matMul U2 L) (idMat (d + r))) = topRows d r (matMul U2 L) := by
      rw [matMul_id_right]
    rw [hEq1, topRows_mul]
    have hiff : sameRowSpanB (matMul (topRows d r (matMul U2 L)) U1) (act R) =
        sameRowSpanB (topRows d r (matMul U2 L)) R := by
      have hspec : SameRowSpan (matMul (topRows d r (matMul U2 L)) U1) (act R) ↔
          SameRowSpan (topRows d r (matMul U2 L)) R := by
        constructor
        · intro h
          exact (sameRowSpan_mul_right_inv U1 (invUT U1) hUV hVU).mp
            (sameRowSpan_trans h (sameRowSpan_symm (hact_span R hR)))
        · intro h
          exact sameRowSpan_trans ((sameRowSpan_mul_right_inv U1 (invUT U1) hUV hVU).mpr h)
            (hact_span R hR)
      cases hb1 : sameRowSpanB (matMul (topRows d r (matMul U2 L)) U1) (act R)
      · cases hb2 : sameRowSpanB (topRows d r (matMul U2 L)) R
        · rfl
        · exact absurd (hspec.mpr ((sameRowSpanB_iff _ _).mp hb2)) (by
            intro hc; rw [(sameRowSpanB_iff _ _).mpr hc] at hb1; cases hb1)
      · cases hb2 : sameRowSpanB (topRows d r (matMul U2 L)) R
        · exact absurd (hspec.mp ((sameRowSpanB_iff _ _).mp hb1)) (by
            intro hc; rw [(sameRowSpanB_iff _ _).mpr hc] at hb2; cases hb2)
        · rfl
    rw [hiff]
  rw [← tvSum_bij (grReps d (d + r)) act (u2lu1CondCount d r U1) (fun _ => 1)
    ((allUT (d + r)).length * (allLT (d + r)).length) (grReps d (d + r)).length
    (grReps_nodup d (d + r)) hact_mem hact_inj]
  unfold tvSum
  apply sumList_congr; intro R hR
  dsimp only
  rw [hcnt R hR]

private def goodRepB (d r : Nat) (R : Mat d (d + r)) : Bool :=
  (allFullRank d r).any (fun M2 => decide (M2 = rightCols d r R))

private theorem goodRepB_iff (d r : Nat) (R : Mat d (d + r)) :
    goodRepB d r R = true ↔ FullRank (rightCols d r R) := by
  unfold goodRepB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨M2, hM2, heq⟩
    rw [← of_decide_eq_true heq]
    exact (mem_allFullRank d r M2).mp hM2
  · intro hR2
    exact ⟨rightCols d r R, (mem_allFullRank d r _).mpr hR2, decide_eq_true rfl⟩

private theorem goodRep_count_rel (d r : Nat) :
    ((grReps d (d + r)).filter (goodRepB d r)).length * (allFullRank d d).length =
    2 ^ (d * d) * (allFullRank d r).length := by
  let lhsList := ((grReps d (d + r)).filter (goodRepB d r)).flatMap
    (fun R => (allFullRank d d).map (fun G => matMul G R))
  let rhsList := (allMats d d).flatMap (fun M1 => (allFullRank d r).map (fun M2 => hcatMat M1 M2))
  have hndL : lhsList.Nodup := by
    apply nodup_flatMap_disj _ (nodup_filter _ (grReps_nodup d (d + r)))
    · intro R hR
      have hRF := grReps_fullRank (List.mem_filter.mp hR).1
      apply nodup_map_inj (fun G => matMul G R) (nodup_allFullRank d d)
      intro G1 _ G2 _ heq
      have h0 : matMul (matAdd G1 G2) R = matZero d (d + r) := by
        rw [matMul_add_left, heq, matAdd_self]
      funext i
      have hx : vecMulMat (matAdd G1 G2 i) R = vecZero (d + r) := funext fun j => congrFun (congrFun h0 i) j
      have hrow := hRF _ hx
      funext j
      simpa [matAdd, vecZero, bool_xor_eq_false_iff] using congrFun hrow j
    · intro R1 hR1 R2 hR2 hne A h1 h2
      rcases List.mem_map.mp h1 with ⟨G1, hG1, rfl⟩
      rcases List.mem_map.mp h2 with ⟨G2, hG2, heq⟩
      have hRF1 := grReps_fullRank (List.mem_filter.mp hR1).1
      have hRF2 := grReps_fullRank (List.mem_filter.mp hR2).1
      have hGF1 := (mem_allFullRank d d G1).mp hG1
      have hGF2 := (mem_allFullRank d d G2).mp hG2
      have hAF := fullRank_mul_gl G1 R1 hGF1 hRF1
      have hs1 := sameRowSpan_symm ((sameRowSpan_iff_gl R1 (matMul G1 R1) hRF1 hAF).mpr ⟨G1, hGF1, rfl⟩)
      have hs2 := sameRowSpan_symm ((sameRowSpan_iff_gl R2 (matMul G1 R1) hRF2 hAF).mpr ⟨G2, hGF2, heq⟩)
      rcases grReps_unique_rep hAF with ⟨_, _, _, huniq⟩
      exact hne ((huniq R1 (List.mem_filter.mp hR1).1 hs1).trans
        (huniq R2 (List.mem_filter.mp hR2).1 hs2).symm)
  have hndR : rhsList.Nodup := by
    apply nodup_flatMap_disj _ (nodup_allMats d d)
    · intro M1 _
      exact nodup_map_inj (hcatMat M1) (nodup_allFullRank d r) fun A1 _ A2 _ heq => by
        have h := congrArg (rightCols d r) heq
        simpa [rightCols_hcatMat] using h
    · intro M1 _ M2 _ hne A h1 h2
      rcases List.mem_map.mp h1 with ⟨A1, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨A2, _, heq⟩
      have h := congrArg (leftCols d r) heq
      rw [leftCols_hcatMat, leftCols_hcatMat] at h
      exact hne h.symm
  have hlenL : lhsList.length = ((grReps d (d + r)).filter (goodRepB d r)).length * (allFullRank d d).length := by
    apply length_flatMap_const _ _ (allFullRank d d).length
    intro R _; simp [List.length_map]
  have hlenR : rhsList.length = 2 ^ (d * d) * (allFullRank d r).length := by
    rw [← length_allMats d d]
    apply length_flatMap_const _ _ (allFullRank d r).length
    intro M1 _; simp [List.length_map]
  rw [← hlenL, ← hlenR]
  apply length_bij lhsList rhsList id hndL hndR
  · intro A hA
    rw [List.mem_flatMap] at hA
    rcases hA with ⟨R, hR, hGA⟩
    rcases List.mem_map.mp hGA with ⟨G, hG, rfl⟩
    have hRmem := (List.mem_filter.mp hR).1
    have hRgd := (goodRepB_iff d r R).mp (List.mem_filter.mp hR).2
    have hGF := (mem_allFullRank d d G).mp hG
    have hRight : rightCols d r (matMul G R) = matMul G (rightCols d r R) := by
      have hr0 := congrArg (matMul G) (hcatMat_left_right R)
      rw [matMul_hcat_left] at hr0
      have hr1 := congrArg (rightCols d r) hr0
      simpa [rightCols_hcatMat] using hr1.symm
    have hFR2 : FullRank (rightCols d r (matMul G R)) := by
      rw [hRight]; exact fullRank_mul_gl G (rightCols d r R) hGF hRgd
    rw [List.mem_flatMap]
    refine ⟨leftCols d r (matMul G R), mem_allMats d d _, ?_⟩
    rw [List.mem_map]
    exact ⟨rightCols d r (matMul G R), (mem_allFullRank d r _).mpr hFR2, hcatMat_left_right _⟩
  · intro A hA
    rw [List.mem_flatMap] at hA
    rcases hA with ⟨M1, _, hM2⟩
    rcases List.mem_map.mp hM2 with ⟨M2, hM2', rfl⟩
    have hM2F := (mem_allFullRank d r M2).mp hM2'
    have hAF : FullRank (hcatMat M1 M2) := fullRank_rightCols M1 M2 hM2F
    rcases grReps_unique_rep hAF with ⟨R, hR, hAR, _⟩
    have hRF := grReps_fullRank hR
    rcases (sameRowSpan_iff_gl R (hcatMat M1 M2) hRF hAF).mp (sameRowSpan_symm hAR) with ⟨G, hGF, hGA⟩
    have hRgd : FullRank (rightCols d r R) := by
      rcases fullRank_gl_left_inv G hGF with ⟨Ginv, hGGinv, _⟩
      have hRight : matMul G (rightCols d r R) = M2 := by
        have hr0 := congrArg (matMul G) (hcatMat_left_right R)
        rw [matMul_hcat_left, hGA] at hr0
        have hr1 := congrArg (rightCols d r) hr0
        simpa [rightCols_hcatMat] using hr1
      rw [← hRight] at hM2F
      intro x hx
      have hx2 : vecMulMat (vecMulMat x Ginv) (matMul G (rightCols d r R)) = vecZero r := by
        rw [vecMulMat_assoc, ← matMul_assoc, hGGinv, matMul_id_left, hx]
      have h0 := hM2F _ hx2
      have h1 := congrArg (fun v => vecMulMat v G) h0
      rw [vecMulMat_assoc, hGGinv, vecMulMat_id, vecMulMat_zero_left] at h1
      exact h1
    refine ⟨hcatMat M1 M2, ?_, rfl⟩
    rw [List.mem_flatMap]
    refine ⟨R, List.mem_filter.mpr ⟨hR, (goodRepB_iff d r R).mpr hRgd⟩, ?_⟩
    rw [List.mem_map]
    exact ⟨G, (mem_allFullRank d d G).mpr hGF, hGA⟩
  · intro x1 _ x2 _ h; exact h

private theorem u2lu1NoU1_good_lower {d r : Nat} (hle : d ≤ r) (R : Mat d (d + r))
    (hR : R ∈ grReps d (d + r)) (hgood : goodRepB d r R = true) :
    (allUT d).length * (allUT r).length * (allLT d).length * (allLT r).length *
      (allFullRank d d).length * 2 ^ (d * (r - d)) ≤
    u2lu1CondCount d r (idMat (d + r)) R := by
  have hRF := grReps_fullRank hR
  have hR2 : FullRank (rightCols d r R) := (goodRepB_iff d r R).mp hgood
  unfold u2lu1CondCount
  rw [sumList_allUT_block]
  have hidCon : sumList (allUT d) (fun T2 => sumList (allMats d r) (fun B =>
      sumList (allUT r) (fun U22 => sumList (allLT (d + r)) (fun L =>
        if sameRowSpanB (topRows d r (matMul (matMul (joinUT T2 B U22) L) (idMat (d + r)))) R then 1 else 0)))) =
      sumList (allUT d) (fun T2 => sumList (allUT r) (fun U22 =>
        sumList (allLT d) (fun L11 => sumList (allLT r) (fun L22 =>
          sumList (allMats d r) (fun B => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0)))))) := by
    apply sumList_congr; intro T2 _
    rw [sumList_swap]
    apply sumList_congr; intro U22 _
    have hid2 : sumList (allMats d r) (fun B => sumList (allLT (d + r)) (fun L =>
        if sameRowSpanB (topRows d r (matMul (matMul (joinUT T2 B U22) L) (idMat (d + r)))) R then 1 else 0)) =
        sumList (allMats d r) (fun B => sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
          sumList (allLT r) (fun L22 =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0)))) := by
      apply sumList_congr; intro B _
      rw [sumList_allLT_block]
      apply sumList_congr; intro L11 _
      apply sumList_congr; intro L21 _
      apply sumList_congr; intro L22 _
      rw [matMul_id_right]
    rw [hid2, sumList_swap]
    apply sumList_congr; intro L11 _
    rw [sumList_swap]
    have hsw1 : sumList (allMats r d) (fun L21 => sumList (allMats d r) (fun B =>
          sumList (allLT r) (fun L22 =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0))) =
        sumList (allMats r d) (fun L21 => sumList (allLT r) (fun L22 =>
          sumList (allMats d r) (fun B =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0))) := by
      apply sumList_congr; intro L21 _; exact sumList_swap _ _ _
    rw [hsw1, sumList_swap]
    apply sumList_congr; intro L22 _
    exact sumList_swap _ _ _
  rw [hidCon]
  have hsum_ge : ∀ T2 ∈ allUT d, ∀ U22 ∈ allUT r, ∀ L11 ∈ allLT d, ∀ L22 ∈ allLT r,
      (allFullRank d d).length * 2 ^ (d * (r - d)) ≤
      sumList (allMats d r) (fun B => sumList (allMats r d) (fun L21 =>
        if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0)) := by
    intro T2 hT2 U22 _ L11 _ L22 hL22
    have hT2u := (mem_allUT d T2).mp hT2
    have hL22l := (mem_allLT r L22).mp hL22
    have hT2mul := mul_invUT T2 hT2u
    have hT2mul2 := (invUT_mul T2 hT2u).1
    have hL22mul := mul_invLT L22 hL22l
    have hL22mul2 := invLT_mul L22 hL22l
    have hT2span : ∀ (M : Mat d (d + r)), SameRowSpan (matMul T2 M) R ↔ SameRowSpan M R := by
      intro M
      constructor
      · intro h v
        have h' := h v
        constructor
        · rintro ⟨x, rfl⟩
          exact h'.mp ⟨vecMulMat x (invUT T2), by rw [vecMulMat_assoc, ← matMul_assoc, hT2mul2, matMul_id_left]⟩
        · intro hv
          rcases h'.mpr hv with ⟨y, rfl⟩
          exact ⟨vecMulMat y T2, vecMulMat_assoc y T2 M⟩
      · intro h v
        have h' := h v
        constructor
        · rintro ⟨x, rfl⟩
          exact h'.mp ⟨vecMulMat x T2, vecMulMat_assoc x T2 M⟩
        · intro hv
          rcases h'.mpr hv with ⟨y, rfl⟩
          exact ⟨vecMulMat y (invUT T2), by rw [vecMulMat_assoc, ← matMul_assoc, hT2mul2, matMul_id_left]⟩
    have hbijB : sumList (allMats d r) (fun B => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0)) =
        sumList (allMats d r) (fun Z => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) := by
      have h1 : sumList (allMats d r) (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 (matMul T2 Z) U22) (joinLT L11 L21 L22))) R then 1 else 0)) =
          sumList (allMats d r) (fun B => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0)) := by
        apply sumList_bij (allMats d r) (allMats d r) (fun Z => matMul T2 Z)
          (fun B => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0))
          (nodup_allMats d r) (nodup_allMats d r)
        · intro _ _; exact mem_allMats d r _
        · intro B _
          refine ⟨matMul (invUT T2) B, mem_allMats d r _, ?_⟩
          rw [← matMul_assoc, hT2mul, matMul_id_left]
        · intro Z1 _ Z2 _ heq
          have h' := congrArg (matMul (invUT T2)) heq
          simpa [← matMul_assoc, hT2mul2, matMul_id_left] using h'
      rw [← h1]
      apply sumList_congr; intro Z _
      apply sumList_congr; intro L21 _
      have hf := topRows_joinUT_joinLT_factor T2 hT2u (matMul T2 Z) U22 L11 L21 L22
      have hZeq : matMul (invUT T2) (matMul T2 Z) = Z := by rw [← matMul_assoc, hT2mul2, matMul_id_left]
      dsimp only at hf
      rw [hZeq] at hf
      rw [hf]
      have hb : sameRowSpanB (matMul T2 (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22))) R =
          sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R := by
        cases hb1 : sameRowSpanB (matMul T2 (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22))) R
        · cases hb2 : sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R
          · rfl
          · exact absurd ((hT2span _).mpr ((sameRowSpanB_iff _ _).mp hb2)) (fun hc => by
              rw [(sameRowSpanB_iff _ _).mpr hc] at hb1; cases hb1)
        · cases hb2 : sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R
          · exact absurd ((hT2span _).mp ((sameRowSpanB_iff _ _).mp hb1)) (fun hc => by
              rw [(sameRowSpanB_iff _ _).mpr hc] at hb2; cases hb2)
          · rfl
      rw [hb]
    rw [hbijB]
    let fullRankB : Mat d r → Bool := fun Z => (allFullRank d r).any (fun X => decide (X = Z))
    have hsplitZ : sumList (allMats d r) (fun Z => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) ≥
        sumList (allFullRank d r) (fun Z => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) := by
      have hleZ : sumList ((allMats d r).filter fullRankB) (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) ≤
          sumList (allMats d r) (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) := by
        rw [sumList_filter_split (allMats d r) fullRankB]; exact Nat.le_add_right _ _
      have heqFR : sumList ((allMats d r).filter fullRankB) (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) =
          sumList (allFullRank d r) (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) := by
        apply sumList_eq_of_nodup_equiv _ _ _ (nodup_filter _ (nodup_allMats d r)) (nodup_allFullRank d r)
        intro Z
        simp only [List.mem_filter, fullRankB, List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨X, hX, rfl⟩⟩; exact hX
        · intro hZ; exact ⟨mem_allMats d r Z, ⟨Z, hZ, rfl⟩⟩
      omega
    have hbijM2 : sumList (allFullRank d r) (fun Z => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) =
        sumList (allFullRank d r) (fun M2 => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul (matMul M2 (invLT L22)) L21)) M2) R then 1 else 0)) := by
      have hsub0 : sumList (allFullRank d r) (fun M2 => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul (matMul M2 (invLT L22)) L21))
              (matMul (matMul M2 (invLT L22)) L22)) R then 1 else 0)) =
          sumList (allFullRank d r) (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0)) := by
        apply sumList_bij (allFullRank d r) (allFullRank d r) (fun M2 => matMul M2 (invLT L22))
          (fun Z => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul Z L21)) (matMul Z L22)) R then 1 else 0))
          (nodup_allFullRank d r) (nodup_allFullRank d r)
        · intro M2 hM2
          exact (mem_allFullRank d r _).mpr (fullRank_mul_right_inv M2 (invLT L22) L22
            ((mem_allFullRank d r _).mp hM2) hL22mul2)
        · intro Z hZ
          refine ⟨matMul Z L22, (mem_allFullRank d r _).mpr (fullRank_mul_right_inv Z L22 (invLT L22)
            ((mem_allFullRank d r _).mp hZ) hL22mul), ?_⟩
          rw [matMul_assoc, hL22mul, matMul_id_right]
        · intro M1 _ M2 _ heq
          have h' := congrArg (fun X => matMul X L22) heq
          simpa [matMul_assoc, hL22mul2, matMul_id_right] using h'
      rw [← hsub0]
      apply sumList_congr; intro M2 _
      apply sumList_congr; intro L21 _
      rw [matMul_assoc M2 (invLT L22) L22, hL22mul2, matMul_id_right]
    have hfib_inner : ∀ M2 ∈ allFullRank d r,
        sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul (matMul M2 (invLT L22)) L21)) M2) R then 1 else 0) =
        2 ^ (d * (r - d)) * sumList (allMats d d) (fun M1 =>
          if sameRowSpanB (hcatMat M1 M2) R then 1 else 0) := by
      intro M2 hM2
      let Z := matMul M2 (invLT L22)
      have hZ : FullRank Z := fullRank_mul_right_inv M2 (invLT L22) L22 ((mem_allFullRank d r _).mp hM2) hL22mul2
      let k : Mat r d → Mat d d := fun L21 => matAdd L11 (matMul Z L21)
      let g : Mat d d → Nat := fun M1 => if sameRowSpanB (hcatMat M1 M2) R then 1 else 0
      have hpart : sumList (allMats r d) (fun L21 => g (k L21)) =
          sumList (allMats d d) (fun M1 =>
            ((allMats r d).filter (fun L21 => decide (k L21 = M1))).length * g M1) := by
        have hstep1 : sumList (allMats r d) (fun L21 => g (k L21)) =
            sumList (allMats r d) (fun L21 => sumList (allMats d d) (fun M1 =>
              if k L21 = M1 then g M1 else 0)) := by
          apply sumList_congr; intro L21 _
          have hkmem : k L21 ∈ allMats d d := mem_allMats d d _
          rw [sumList_eraseDec (k L21) (allMats d d) (fun M1 => if k L21 = M1 then g M1 else 0) hkmem]
          have hz : sumList (eraseDec (k L21) (allMats d d)) (fun M1 => if k L21 = M1 then g M1 else 0) = 0 := by
            have hc : sumList (eraseDec (k L21) (allMats d d)) (fun M1 => if k L21 = M1 then g M1 else 0) =
                sumList (eraseDec (k L21) (allMats d d)) (fun _ => 0) := by
              apply sumList_congr; intro M1 hM1
              have hne := mem_of_mem_eraseDec_ne (nodup_allMats d d) hM1
              simp [hne.symm]
            rw [hc, sumList_const]; simp
          rw [hz]; simp
        rw [hstep1, sumList_swap]
        apply sumList_congr; intro M1 _
        have hlen : ((allMats r d).filter (fun L21 => decide (k L21 = M1))).length * g M1 =
            sumList ((allMats r d).filter (fun L21 => decide (k L21 = M1))) (fun _ => g M1) := by
          rw [sumList_const]
        rw [hlen, sumList_filter_eq_sumList_ite]
        apply sumList_congr; intro L21 _
        simp only [decide_eq_true_eq]
      change sumList (allMats r d) (fun L21 => g (k L21)) = _
      rw [hpart, ← sumList_mul_left (2 ^ (d * (r - d))) (allMats d d) g]
      apply sumList_congr; intro M1 _
      congr 1
      have hfil : (allMats r d).filter (fun L21 => decide (k L21 = M1)) =
          (allMats r d).filter (fun L21 => decide (matMul Z L21 = matAdd M1 L11)) := by
        congr 1
        funext L21
        by_cases h1 : k L21 = M1
        · have h2 : matMul Z L21 = matAdd M1 L11 := by
            have h' := congrArg (matAdd L11) h1
            dsimp only [k] at h'
            rw [← matAdd_assoc, matAdd_self, matAdd_comm (matZero _ _), matAdd_zero] at h'
            rw [h', matAdd_comm]
          simp [h1, h2]
        · have h2 : matMul Z L21 ≠ matAdd M1 L11 := by
            intro hc
            apply h1
            dsimp only [k]
            rw [hc, matAdd_comm M1 L11, ← matAdd_assoc, matAdd_self, matAdd_comm (matZero _ _), matAdd_zero]
          simp [h1, h2]
      rw [hfil]
      exact allMats_col_fiber_len hle Z hZ (matAdd M1 L11)
    have hge_M : (allFullRank d d).length ≤
        sumList (allFullRank d r) (fun M2 => sumList (allMats d d) (fun M1 =>
          if sameRowSpanB (hcatMat M1 M2) R then 1 else 0)) := by
      let pairs := (allFullRank d r).flatMap (fun M2 => (allMats d d).map (fun M1 => (M1, M2)))
      let goodP := pairs.filter (fun p => sameRowSpanB (hcatMat p.1 p.2) R)
      have hndP : pairs.Nodup := by
        apply nodup_flatMap_disj _ (nodup_allFullRank d r)
        · intro M2 _
          exact nodup_map_inj (fun M1 => (M1, M2)) (nodup_allMats d d) fun _ _ _ _ h => (Prod.mk.inj h).1
        · intro M1 _ M2 _ hne z hz1 hz2
          rw [List.mem_map] at hz1 hz2
          rcases hz1 with ⟨A1, _, rfl⟩
          rcases hz2 with ⟨A2, _, h⟩
          exact hne (Prod.mk.inj h).2.symm
      have hlenG : sumList (allFullRank d r) (fun M2 => sumList (allMats d d) (fun M1 =>
          if sameRowSpanB (hcatMat M1 M2) R then 1 else 0)) = goodP.length := by
        have hp : sumList (allFullRank d r) (fun M2 => sumList (allMats d d) (fun M1 =>
              if sameRowSpanB (hcatMat M1 M2) R then 1 else 0)) =
            sumList pairs (fun p => if sameRowSpanB (hcatMat p.1 p.2) R then 1 else 0) := by
          dsimp only [pairs]
          rw [sumList_flatMap]
          apply sumList_congr; intro M2 _
          rw [sumList_map]
        rw [hp]
        have hf := sumList_filter_eq_sumList_ite pairs (fun p => sameRowSpanB (hcatMat p.1 p.2) R) (fun _ => 1)
        rw [sumList_const] at hf
        simpa [Nat.mul_one] using hf.symm
      rw [hlenG]
      let fG : Mat d d → Mat d d × Mat d r := fun G => (leftCols d r (matMul G R), rightCols d r (matMul G R))
      have hmapG : ∀ G ∈ allFullRank d d, fG G ∈ goodP := by
        intro G hG
        have hGF := (mem_allFullRank d d G).mp hG
        have hRight : rightCols d r (matMul G R) = matMul G (rightCols d r R) := by
          have hr0 := congrArg (matMul G) (hcatMat_left_right R)
          rw [matMul_hcat_left] at hr0
          have hr1 := congrArg (rightCols d r) hr0
          simpa [rightCols_hcatMat] using hr1.symm
        have hFR2 : FullRank (rightCols d r (matMul G R)) := by
          rw [hRight]; exact fullRank_mul_gl G (rightCols d r R) hGF hR2
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨rightCols d r (matMul G R), (mem_allFullRank d r _).mpr hFR2, ?_⟩
          rw [List.mem_map]
          exact ⟨leftCols d r (matMul G R), mem_allMats d d _, rfl⟩
        · rw [hcatMat_left_right]
          exact (sameRowSpanB_iff (matMul G R) R).mpr
            (sameRowSpan_symm ((sameRowSpan_iff_gl R (matMul G R) hRF
              (fullRank_mul_gl G R hGF hRF)).mpr ⟨G, hGF, rfl⟩))
      have hinjG : ∀ G1 ∈ allFullRank d d, ∀ G2 ∈ allFullRank d d, fG G1 = fG G2 → G1 = G2 := by
        intro G1 _ G2 _ heq
        have hmul : matMul G1 R = matMul G2 R := by
          rw [← hcatMat_left_right (matMul G1 R), ← hcatMat_left_right (matMul G2 R)]
          have h1 : leftCols d r (matMul G1 R) = leftCols d r (matMul G2 R) := (Prod.mk.inj heq).1
          have h2 : rightCols d r (matMul G1 R) = rightCols d r (matMul G2 R) := (Prod.mk.inj heq).2
          rw [h1, h2]
        have h0 : matMul (matAdd G1 G2) R = matZero d (d + r) := by
          rw [matMul_add_left, hmul, matAdd_self]
        funext i
        have hx : vecMulMat (matAdd G1 G2 i) R = vecZero (d + r) := funext fun j => congrFun (congrFun h0 i) j
        have hrow := hRF _ hx
        funext j
        simpa [matAdd, vecZero, bool_xor_eq_false_iff] using congrFun hrow j
      have hsubL : ∀ (xs ys : List (Mat d d × Mat d r)), xs.Nodup → ys.Nodup → (∀ z ∈ xs, z ∈ ys) →
          xs.length ≤ ys.length := by
        intro xs ys hxs hys hmem
        induction xs generalizing ys with
        | nil => exact Nat.zero_le _
        | cons a rest ih =>
            rw [List.nodup_cons] at hxs
            have ha : a ∈ ys := hmem a (.head _)
            have hlen : ys.length = 1 + (eraseDec a ys).length := by
              have hs := sumList_eraseDec a ys (fun _ => 1) ha
              simpa [sumList_const] using hs
            have hle' := ih (eraseDec a ys) hxs.2 (nodup_eraseDec a hys) fun z hz =>
              mem_eraseDec_of_ne (fun h => hxs.1 (h ▸ hz)) (hmem z (.tail _ hz))
            simp only [List.length_cons]; omega
      have hlenMap : (allFullRank d d).length = ((allFullRank d d).map fG).length := by simp
      rw [hlenMap]
      apply hsubL ((allFullRank d d).map fG) goodP (nodup_map_inj fG (nodup_allFullRank d d) hinjG)
        (nodup_filter _ hndP)
      intro p hp
      rcases List.mem_map.mp hp with ⟨G, hG, rfl⟩
      exact hmapG G hG
    have h1 : (allFullRank d d).length * 2 ^ (d * (r - d)) ≤
        sumList (allFullRank d r) (fun M2 => sumList (allMats r d) (fun L21 =>
          if sameRowSpanB (hcatMat (matAdd L11 (matMul (matMul M2 (invLT L22)) L21)) M2) R then 1 else 0)) := by
      rw [Nat.mul_comm]
      have hmul := Nat.mul_le_mul_left (2 ^ (d * (r - d))) hge_M
      rw [← sumList_mul_left] at hmul
      have hcon : sumList (allFullRank d r) (fun M2 => 2 ^ (d * (r - d)) * sumList (allMats d d) (fun M1 =>
            if sameRowSpanB (hcatMat M1 M2) R then 1 else 0)) =
          sumList (allFullRank d r) (fun M2 => sumList (allMats r d) (fun L21 =>
            if sameRowSpanB (hcatMat (matAdd L11 (matMul (matMul M2 (invLT L22)) L21)) M2) R then 1 else 0)) := by
        apply sumList_congr; intro M2 hM2; exact (hfib_inner M2 hM2).symm
      exact Nat.le_trans hmul (Nat.le_of_eq hcon)
    exact Nat.le_trans (Nat.le_trans h1 (Nat.le_of_eq hbijM2.symm)) hsplitZ
  calc (allUT d).length * (allUT r).length * (allLT d).length * (allLT r).length *
        (allFullRank d d).length * 2 ^ (d * (r - d))
    _ = (allUT d).length * ((allUT r).length * ((allLT d).length *
          ((allLT r).length * ((allFullRank d d).length * 2 ^ (d * (r - d)))))) := by
        simp only [Nat.mul_assoc]
    _ = sumList (allUT d) (fun _ => sumList (allUT r) (fun _ => sumList (allLT d) (fun _ =>
          sumList (allLT r) (fun _ => (allFullRank d d).length * 2 ^ (d * (r - d)))))) := by
        simp only [sumList_const]
    _ ≤ sumList (allUT d) (fun T2 => sumList (allUT r) (fun U22 =>
          sumList (allLT d) (fun L11 => sumList (allLT r) (fun L22 =>
            sumList (allMats d r) (fun B => sumList (allMats r d) (fun L21 =>
              if sameRowSpanB (topRows d r (matMul (joinUT T2 B U22) (joinLT L11 L21 L22))) R then 1 else 0)))))) := by
        apply sumList_le_sumList; intro T2 hT2
        apply sumList_le_sumList; intro U22 hU22
        apply sumList_le_sumList; intro L11 hL11
        apply sumList_le_sumList; intro L22 hL22
        exact hsum_ge T2 hT2 U22 hU22 L11 hL11 L22 hL22

private theorem fullRankCount_pos : ∀ (d m : Nat), d ≤ m → 0 < fullRankCount d m
  | 0, _, _ => Nat.zero_lt_succ 0
  | d + 1, m, hdm => by
      have h1 : 0 < fullRankCount d m := fullRankCount_pos d m (Nat.le_trans (Nat.le_succ d) hdm)
      have hlt : 2 ^ d < 2 ^ m := Nat.pow_lt_pow_right (by decide) hdm
      rw [fullRankCount]
      exact Nat.mul_pos h1 (by omega)

private theorem weierstrass_prod_bound : ∀ (d r : Nat), d ≤ r →
    (2 ^ (d * r) - fullRankCount d r) * 2 ^ r ≤ (2 ^ d - 1) * 2 ^ (d * r)
  | 0, r, _ => by simp [fullRankCount]
  | d + 1, r, hdr => by
      have hdr0 : d ≤ r := Nat.le_trans (Nat.le_succ d) hdr
      have ih := weierstrass_prod_bound d r hdr0
      have hBR : fullRankCount d r ≤ 2 ^ (d * r) := fullRankCount_le_pow d r
      have hTd : 2 ^ d ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hdr0
      have h1T : 1 ≤ 2 ^ d := Nat.two_pow_pos d
      rw [fullRankCount, show (d + 1) * r = d * r + r from by rw [Nat.add_mul, Nat.one_mul], Nat.pow_add]
      have hid : 2 ^ (d * r) * 2 ^ r - fullRankCount d r * (2 ^ r - 2 ^ d) =
          (2 ^ (d * r) - fullRankCount d r) * 2 ^ r + fullRankCount d r * 2 ^ d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
        have h1 : fullRankCount d r * 2 ^ r ≤ 2 ^ (d * r) * 2 ^ r := Nat.mul_le_mul_right _ hBR
        have h2 : fullRankCount d r * 2 ^ d ≤ fullRankCount d r * 2 ^ r := Nat.mul_le_mul_left _ hTd
        omega
      rw [hid, Nat.add_mul]
      have hpart1 : (2 ^ (d * r) - fullRankCount d r) * 2 ^ r * 2 ^ r ≤
          (2 ^ d - 1) * 2 ^ (d * r) * 2 ^ r := Nat.mul_le_mul_right _ ih
      have hpart2 : fullRankCount d r * 2 ^ d * 2 ^ r ≤ 2 ^ d * 2 ^ (d * r) * 2 ^ r := by
        apply Nat.mul_le_mul_right
        rw [Nat.mul_comm (2 ^ d)]
        exact Nat.mul_le_mul_right _ hBR
      have hsum := Nat.add_le_add hpart1 hpart2
      have hcomb : (2 ^ d - 1) * 2 ^ (d * r) * 2 ^ r + 2 ^ d * 2 ^ (d * r) * 2 ^ r =
          (2 ^ (d + 1) - 1) * (2 ^ (d * r) * 2 ^ r) := by
        rw [← Nat.add_mul, ← Nat.add_mul, Nat.pow_succ]
        have hsub : 2 ^ d - 1 + 2 ^ d = 2 ^ d * 2 - 1 := by omega
        rw [hsub, Nat.mul_assoc]
      exact Nat.le_trans hsum (Nat.le_of_eq hcomb)

/-- Analytic `U_2 L U_1` Grassmannian TV-distance upper bound for all `1 ≤ d` and `2 * d ≤ m`
(`m = d + r`, `d ≤ r`):
`Delta(D_d, U_d) ≤ 1 - prod_{i=0}^{d-1}(1 - 2^{i-(m-d)}) ≤ (2^d - 1)/2^{m-d} < 2^{2d-m}`
expressed in exact cross-multiplied `Nat` arithmetic with `tvSum`. -/
theorem grassmann_u2lu1_tv_bound (d r : Nat) (_hd : 1 ≤ d) (hle : d ≤ r) :
    let Gr := grReps d (d + r)
    let Wtot := 2 ^ (3 * triCount (d + r))
    let Pd := fullRankCount d r
    let Qd := 2 ^ (d * r)
    tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * Qd ≤
      2 * Wtot * Gr.length * (Qd - Pd) ∧
    (Qd - Pd) * 2 ^ r ≤ (2 ^ d - 1) * Qd ∧
    tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ r <
      2 * Wtot * Gr.length * 2 ^ d := by
  dsimp only
  let Gr := grReps d (d + r)
  let W_U2L := (allUT (d + r)).length * (allLT (d + r)).length
  let Wtot := 2 ^ (3 * triCount (d + r))
  let C0 := (allUT d).length * (allUT r).length * (allLT d).length * (allLT r).length
  let low := C0 * (allFullRank d d).length * 2 ^ (d * (r - d))
  have hW_U2L : W_U2L = C0 * 2 ^ (d * r) * 2 ^ (d * r) := by
    dsimp only [W_U2L, C0]
    rw [length_allUT, length_allLT, length_allUT, length_allUT, length_allLT, length_allLT,
      triCount_add, Nat.pow_add, Nat.pow_add]
    ac_rfl
  have hWtot_eq : Wtot = (allUT (d + r)).length * W_U2L := by
    dsimp only [Wtot, W_U2L]
    rw [length_allUT, length_allLT, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hlow_le : low * Gr.length ≤ W_U2L := by
    have hmul : low * Gr.length * 2 ^ (d * d) ≤ W_U2L * 2 ^ (d * d) := by
      have hLHS : low * Gr.length * 2 ^ (d * d) = C0 * (allFullRank d (d + r)).length * 2 ^ (d * r) := by
        dsimp only [low, Gr]
        have hdd : 2 ^ (d * (r - d)) * 2 ^ (d * d) = 2 ^ (d * r) := by
          rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
        calc C0 * (allFullRank d d).length * 2 ^ (d * (r - d)) * (grReps d (d + r)).length * 2 ^ (d * d)
          _ = C0 * ((grReps d (d + r)).length * (allFullRank d d).length) * (2 ^ (d * (r - d)) * 2 ^ (d * d)) := by
              ac_rfl
          _ = C0 * (allFullRank d (d + r)).length * 2 ^ (d * r) := by
              rw [← grReps_card_rel d (d + r), hdd]
      have hRHS : W_U2L * 2 ^ (d * d) = C0 * 2 ^ (d * (d + r)) * 2 ^ (d * r) := by
        rw [hW_U2L]
        have hpow : 2 ^ (d * r) * 2 ^ (d * d) = 2 ^ (d * (d + r)) := by
          rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_comm r d]
        calc C0 * 2 ^ (d * r) * 2 ^ (d * r) * 2 ^ (d * d)
          _ = C0 * (2 ^ (d * r) * 2 ^ (d * d)) * 2 ^ (d * r) := by ac_rfl
          _ = C0 * 2 ^ (d * (d + r)) * 2 ^ (d * r) := by rw [hpow]
      rw [hLHS, hRHS, length_allFullRank]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact fullRankCount_le_pow d (d + r)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos (d * d))
  have hgcount_low : (Gr.filter (goodRepB d r)).length * low = C0 * 2 ^ (d * r) * fullRankCount d r := by
    have hmul : (Gr.filter (goodRepB d r)).length * low * 2 ^ (d * d) =
        C0 * 2 ^ (d * r) * fullRankCount d r * 2 ^ (d * d) := by
      have hdd : 2 ^ (d * (r - d)) * 2 ^ (d * d) = 2 ^ (d * r) := by
        rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
      dsimp only [low, Gr]
      calc (List.filter (goodRepB d r) (grReps d (d + r))).length *
            (C0 * (allFullRank d d).length * 2 ^ (d * (r - d))) * 2 ^ (d * d)
        _ = C0 * ((List.filter (goodRepB d r) (grReps d (d + r))).length * (allFullRank d d).length) *
              (2 ^ (d * (r - d)) * 2 ^ (d * d)) := by
            ac_rfl
        _ = C0 * (2 ^ (d * d) * (allFullRank d r).length) * 2 ^ (d * r) := by
            rw [goodRep_count_rel d r, hdd]
        _ = C0 * 2 ^ (d * r) * fullRankCount d r * 2 ^ (d * d) := by
            rw [length_allFullRank]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (d * d)) hmul
  have hdiff : W_U2L - (Gr.filter (goodRepB d r)).length * low =
      C0 * 2 ^ (d * r) * (2 ^ (d * r) - fullRankCount d r) := by
    rw [hW_U2L, hgcount_low, Nat.mul_sub_left_distrib]
  have hid_tv : tvSum Gr (u2lu1CondCount d r (idMat (d + r))) (fun _ => 1) W_U2L Gr.length ≤
      2 * Gr.length * (C0 * 2 ^ (d * r) * (2 ^ (d * r) - fullRankCount d r)) := by
    rw [← hdiff]
    apply tvSum_le_of_good Gr (u2lu1CondCount d r (idMat (d + r))) W_U2L
      (u2lu1CondCount_total d r (idMat (d + r)) (fun i j => ⟨fun h => by
        have hne : i.val ≠ j.val := by omega
        simp [idMat, hne], fun h => by simp [idMat, h]⟩))
      (goodRepB d r) low (fun R hR hgd => u2lu1NoU1_good_lower hle R hR hgd) hlow_le
  have havg : tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length ≤
      (allUT (d + r)).length * tvSum Gr (u2lu1CondCount d r (idMat (d + r))) (fun _ => 1) W_U2L Gr.length := by
    rw [hWtot_eq]
    have h1 := tvSum_avg_le Gr (allUT (d + r)) (u2lu1CondCount d r) (fun _ => 1) W_U2L Gr.length
    have h2 : sumList (allUT (d + r)) (fun U1 =>
          tvSum Gr (u2lu1CondCount d r U1) (fun _ => 1) W_U2L Gr.length) =
        (allUT (d + r)).length *
          tvSum Gr (u2lu1CondCount d r (idMat (d + r))) (fun _ => 1) W_U2L Gr.length := by
      rw [sumList_congr (allUT (d + r)) _ (fun _ =>
          tvSum Gr (u2lu1CondCount d r (idMat (d + r))) (fun _ => 1) W_U2L Gr.length)
        (fun U1 hU1 => u2lu1CondCount_tv_invariant d r U1 ((mem_allUT _ _).mp hU1))]
      exact sumList_const _ _
    exact Nat.le_trans h1 (Nat.le_of_eq h2)
  have hpart1 : tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ (d * r) ≤
      2 * Wtot * Gr.length * (2 ^ (d * r) - fullRankCount d r) := by
    have hmul := Nat.mul_le_mul_right (2 ^ (d * r)) (Nat.le_trans havg (Nat.mul_le_mul_left _ hid_tv))
    have hEq : (allUT (d + r)).length * (2 * Gr.length * (C0 * 2 ^ (d * r) *
          (2 ^ (d * r) - fullRankCount d r))) * 2 ^ (d * r) =
        2 * Wtot * Gr.length * (2 ^ (d * r) - fullRankCount d r) := by
      rw [hWtot_eq, hW_U2L]
      ac_rfl
    exact Nat.le_trans hmul (Nat.le_of_eq hEq)
  have hpart2 : (2 ^ (d * r) - fullRankCount d r) * 2 ^ r ≤ (2 ^ d - 1) * 2 ^ (d * r) :=
    weierstrass_prod_bound d r hle
  have hpart3 : tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ r <
      2 * Wtot * Gr.length * 2 ^ d := by
    have hGr_pos : 0 < Gr.length := by
      by_cases h0 : Gr.length = 0
      · exfalso
        have hlen := grReps_card_rel d (d + r)
        rw [h0, Nat.zero_mul, length_allFullRank] at hlen
        have hpos := fullRankCount_pos d (d + r) (Nat.le_add_right d r)
        omega
      · exact Nat.pos_of_ne_zero h0
    have hWtot_pos : 0 < Wtot := Nat.two_pow_pos _
    have hQd_pos : 0 < 2 ^ (d * r) := Nat.two_pow_pos _
    have h1d : 1 ≤ 2 ^ d := Nat.two_pow_pos d
    have hstep1 : tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ r * 2 ^ (d * r) ≤
        2 * Wtot * Gr.length * ((2 ^ d - 1) * 2 ^ (d * r)) := by
      calc tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ r * 2 ^ (d * r)
        _ = tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ (d * r) * 2 ^ r := by
            simp only [Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 * Wtot * Gr.length * (2 ^ (d * r) - fullRankCount d r) * 2 ^ r :=
            Nat.mul_le_mul_right _ hpart1
        _ = 2 * Wtot * Gr.length * ((2 ^ (d * r) - fullRankCount d r) * 2 ^ r) := by
            simp only [Nat.mul_assoc]
        _ ≤ 2 * Wtot * Gr.length * ((2 ^ d - 1) * 2 ^ (d * r)) :=
            Nat.mul_le_mul_left _ hpart2
    have hstrict : (2 ^ d - 1) * 2 ^ (d * r) < 2 ^ d * 2 ^ (d * r) := by
      apply Nat.mul_lt_mul_of_pos_right (by omega) hQd_pos
    have hstep2 : 2 * Wtot * Gr.length * ((2 ^ d - 1) * 2 ^ (d * r)) <
        2 * Wtot * Gr.length * 2 ^ d * 2 ^ (d * r) := by
      have hposC : 0 < 2 * Wtot * Gr.length := Nat.mul_pos (Nat.mul_pos (by decide) hWtot_pos) hGr_pos
      rw [Nat.mul_assoc (2 * Wtot * Gr.length) (2 ^ d) (2 ^ (d * r))]
      exact Nat.mul_lt_mul_of_pos_left hstrict hposC
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hstep1 hstep2)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ## Section 6: Exact First-Coordinate Bias `Pr[e_0 ∈ F] = (2^d - 1)/2^m + 2^{d - 2m}` -/

def u2lu1HitsE0Count (d r : Nat) : Nat :=
  sumList (allUT (d + r)) (fun U2 =>
    sumList (allLT (d + r)) (fun L =>
      sumList (allUT (d + r)) (fun U1 =>
        if inRowSpanB (topRows d r (matMul (matMul U2 L) U1)) (basisVec (d + r) 0) then 1 else 0)))

private def cons0Vec {n : Nat} (hn : 1 ≤ n) (b : Bool) (v : Vec (n - 1)) : Vec n :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by omega⟩

private def tail0Vec {n : Nat} (_hn : 1 ≤ n) (w : Vec n) : Vec (n - 1) :=
  fun i => w ⟨i.val + 1, by omega⟩

private theorem cons0Vec_eq_iff {n : Nat} (hn : 1 ≤ n) (b1 b2 : Bool) (v1 v2 : Vec (n - 1)) :
    cons0Vec hn b1 v1 = cons0Vec hn b2 v2 ↔ b1 = b2 ∧ v1 = v2 := by
  constructor
  · intro h
    refine ⟨?_, funext fun ⟨i, hi⟩ => ?_⟩
    · have h0 := congrFun h ⟨0, hn⟩
      simpa [cons0Vec] using h0
    · have hi1 := congrFun h ⟨i + 1, by omega⟩
      have hne : i + 1 ≠ 0 := by omega
      simpa [cons0Vec, hne] using hi1
  · rintro ⟨rfl, rfl⟩; rfl

private theorem vec_eq_cons0Vec {n : Nat} (hn : 1 ≤ n) (w : Vec n) :
    w = cons0Vec hn (w ⟨0, hn⟩) (tail0Vec hn w) := by
  funext ⟨i, hi⟩
  by_cases hi0 : i = 0
  · subst hi0; simp [cons0Vec]
  · simp only [cons0Vec, hi0, ↓reduceDIte, tail0Vec]
    congr 1; exact Fin.ext (by dsimp; omega)

private def buildUT0 {n : Nat} (hn : 1 ≤ n) (v : Vec (n - 1)) (W : Mat (n - 1) (n - 1)) : Mat n n :=
  fun i j =>
    if hi : i.val = 0 then
      if hj : j.val = 0 then true else v ⟨j.val - 1, by omega⟩
    else
      if hj : j.val = 0 then false else W ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

private def tailRow0UT {n : Nat} (_hn : 1 ≤ n) (U : Mat n n) : Vec (n - 1) :=
  fun j => U ⟨0, _hn⟩ ⟨j.val + 1, by omega⟩

private def tailBotRightUT {n : Nat} (_hn : 1 ≤ n) (U : Mat n n) : Mat (n - 1) (n - 1) :=
  fun i j => U ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

private theorem buildUT0_eq_iff {n : Nat} (hn : 1 ≤ n) (v1 v2 : Vec (n - 1))
    (W1 W2 : Mat (n - 1) (n - 1)) :
    buildUT0 hn v1 W1 = buildUT0 hn v2 W2 ↔ v1 = v2 ∧ W1 = W2 := by
  constructor
  · intro h
    refine ⟨funext fun ⟨j, hj⟩ => ?_, funext fun ⟨i, hi⟩ => funext fun ⟨j, hj⟩ => ?_⟩
    · have h0j := congrFun (congrFun h ⟨0, hn⟩) ⟨j + 1, by omega⟩
      have hne : j + 1 ≠ 0 := by omega
      simpa [buildUT0, hne] using h0j
    · have hij := congrFun (congrFun h ⟨i + 1, by omega⟩) ⟨j + 1, by omega⟩
      have hni : i + 1 ≠ 0 := by omega
      have hnj : j + 1 ≠ 0 := by omega
      simpa [buildUT0, hni, hnj] using hij
  · rintro ⟨rfl, rfl⟩; rfl

private theorem isUnitUpper_buildUT0 {n : Nat} (hn : 1 ≤ n) (v : Vec (n - 1))
    (W : Mat (n - 1) (n - 1)) :
    IsUnitUpper (buildUT0 hn v W) ↔ IsUnitUpper W := by
  constructor
  · intro h i j
    have hij := h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
    have hni : i.val + 1 ≠ 0 := by omega
    have hnj : j.val + 1 ≠ 0 := by omega
    constructor
    · intro hji; simpa [buildUT0, hni, hnj] using hij.1 (Nat.add_lt_add_right hji 1)
    · intro hji; simpa [buildUT0, hni, hnj] using hij.2 (congrArg (· + 1) hji)
  · intro h i j
    constructor
    · intro hji
      by_cases hi : i.val = 0
      · omega
      · by_cases hj : j.val = 0
        · simp [buildUT0, hi, hj]
        · simp only [buildUT0, hi, ↓reduceDIte, hj]
          exact (h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩).1 (by dsimp; omega)
    · intro hij
      by_cases hi : i.val = 0
      · have hj : j.val = 0 := by omega
        simp [buildUT0, hi, hj]
      · have hj : j.val ≠ 0 := by omega
        simp only [buildUT0, hi, ↓reduceDIte, hj]
        exact (h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩).2 (by dsimp; omega)

private theorem ut_eq_buildUT0 {n : Nat} (hn : 1 ≤ n) (U : Mat n n) (hU : IsUnitUpper U) :
    U = buildUT0 hn (tailRow0UT hn U) (tailBotRightUT hn U) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; simp only [buildUT0, ↓reduceDIte]; exact (hU ⟨0, hn⟩ ⟨0, hn⟩).2 rfl
    · simp only [buildUT0, ↓reduceDIte, hj0, tailRow0UT]
      congr 1; exact Fin.ext (by dsimp; omega)
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [buildUT0, hi0, ↓reduceDIte]
      exact (hU ⟨i, hi⟩ ⟨0, hn⟩).1 (Nat.pos_of_ne_zero hi0)
    · simp only [buildUT0, hi0, ↓reduceDIte, hj0, tailBotRightUT]
      congr 1 <;> exact Fin.ext (by dsimp; omega)

private theorem sumList_allUT_peel0 {n : Nat} (hn : 1 ≤ n) (f : Mat n n → Nat) :
    sumList (allUT n) f =
    sumList (allVecs (n - 1)) (fun v => sumList (allUT (n - 1)) (fun W => f (buildUT0 hn v W))) := by
  let pairs := (allVecs (n - 1)).flatMap (fun v => (allUT (n - 1)).map (fun W => (v, W)))
  have hndP : pairs.Nodup := by
    apply nodup_flatMap_disj _ (nodup_allVecs (n - 1))
    · intro v _
      exact nodup_map_inj (fun W => (v, W)) (nodup_allUT (n - 1)) fun _ _ _ _ h => (Prod.mk.inj h).2
    · intro v1 _ v2 _ hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨W1, _, rfl⟩; rcases hz2 with ⟨W2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hsumP : sumList pairs (fun p => f (buildUT0 hn p.1 p.2)) =
      sumList (allVecs (n - 1)) (fun v => sumList (allUT (n - 1)) (fun W => f (buildUT0 hn v W))) := by
    dsimp only [pairs]
    rw [sumList_flatMap]
    apply sumList_congr; intro v _
    rw [sumList_map]
  rw [← hsumP]
  symm
  apply sumList_bij pairs (allUT n) (fun p => buildUT0 hn p.1 p.2) f hndP (nodup_allUT n)
  · intro p hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨v, _, hWv⟩
    rcases List.mem_map.mp hWv with ⟨W, hW, rfl⟩
    exact (mem_allUT n _).mpr ((isUnitUpper_buildUT0 hn v W).mpr ((mem_allUT (n - 1) W).mp hW))
  · intro U hU
    have hUT := (mem_allUT n U).mp hU
    refine ⟨(tailRow0UT hn U, tailBotRightUT hn U), ?_, (ut_eq_buildUT0 hn U hUT).symm⟩
    rw [List.mem_flatMap]
    refine ⟨tailRow0UT hn U, mem_allVecs (n - 1) _, List.mem_map.mpr ⟨tailBotRightUT hn U, ?_, rfl⟩⟩
    exact (mem_allUT (n - 1) _).mpr ((isUnitUpper_buildUT0 hn (tailRow0UT hn U) (tailBotRightUT hn U)).mp
      (ut_eq_buildUT0 hn U hUT ▸ hUT))
  · intro p1 _ p2 _ heq
    have h := (buildUT0_eq_iff hn p1.1 p2.1 p1.2 p2.2).mp heq
    rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
    exact Prod.ext h.1 h.2

private theorem sumList_allLT_peel0 {n : Nat} (hn : 1 ≤ n) (f : Mat n n → Nat) :
    sumList (allLT n) f =
    sumList (allVecs (n - 1)) (fun v => sumList (allLT (n - 1)) (fun W =>
      f (transpose (buildUT0 hn v (transpose W))))) := by
  rw [allLT, sumList_map, sumList_allUT_peel0 hn]
  apply sumList_congr; intro v _
  rw [allLT, sumList_map]
  apply sumList_congr; intro U _
  simp only [transpose_transpose]

private theorem vecMulMat_basis0_buildUT0 {n : Nat} (hn : 1 ≤ n) (v : Vec (n - 1))
    (W : Mat (n - 1) (n - 1)) :
    vecMulMat (basisVec n 0) (buildUT0 hn v W) = cons0Vec hn true v := by
  funext ⟨j, hj⟩
  rw [vecMulMat_basis ⟨0, hn⟩ (buildUT0 hn v W)]
  by_cases hj0 : j = 0
  · subst hj0; simp [buildUT0, cons0Vec]
  · simp [buildUT0, cons0Vec, hj0]

private theorem col0_transpose_buildUT0 {n : Nat} (hn : 1 ≤ n) (v : Vec (n - 1))
    (W : Mat (n - 1) (n - 1)) :
    (fun i => transpose (buildUT0 hn v W) i ⟨0, hn⟩) = cons0Vec hn true v := by
  funext ⟨i, hi⟩
  by_cases hi0 : i = 0
  · subst hi0; simp [transpose, buildUT0, cons0Vec]
  · simp [transpose, buildUT0, cons0Vec, hi0]

private def addCol0Mat {r c : Nat} (hc : 1 ≤ c) (y : Vec r) (M : Mat r (c - 1)) : Mat r c :=
  fun i j => if h : j.val = 0 then y i else M i ⟨j.val - 1, by omega⟩

private def col0Mat {r c : Nat} (hc : 1 ≤ c) (A : Mat r c) : Vec r := fun i => A i ⟨0, hc⟩
private def restColsMat {r c : Nat} (_hc : 1 ≤ c) (A : Mat r c) : Mat r (c - 1) :=
  fun i j => A i ⟨j.val + 1, by omega⟩

private theorem addCol0Mat_eq_iff {r c : Nat} (hc : 1 ≤ c) (y1 y2 : Vec r) (M1 M2 : Mat r (c - 1)) :
    addCol0Mat hc y1 M1 = addCol0Mat hc y2 M2 ↔ y1 = y2 ∧ M1 = M2 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => funext fun ⟨j, hj⟩ => ?_⟩
    · have h0 := congrFun (congrFun h i) ⟨0, hc⟩
      simpa [addCol0Mat] using h0
    · have hij := congrFun (congrFun h i) ⟨j + 1, by omega⟩
      have hne : j + 1 ≠ 0 := by omega
      simpa [addCol0Mat, hne] using hij
  · rintro ⟨rfl, rfl⟩; rfl

private theorem mat_eq_addCol0Mat {r c : Nat} (hc : 1 ≤ c) (A : Mat r c) :
    A = addCol0Mat hc (col0Mat hc A) (restColsMat hc A) := by
  funext i ⟨j, hj⟩
  by_cases hj0 : j = 0
  · subst hj0; simp [addCol0Mat, col0Mat]
  · simp only [addCol0Mat, hj0, ↓reduceDIte, restColsMat]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem sumList_allMats_peel0 {r c : Nat} (hc : 1 ≤ c) (f : Mat r c → Nat) :
    sumList (allMats r c) f =
    sumList (allVecs r) (fun y => sumList (allMats r (c - 1)) (fun M => f (addCol0Mat hc y M))) := by
  let pairs := (allVecs r).flatMap (fun y => (allMats r (c - 1)).map (fun M => (y, M)))
  have hndP : pairs.Nodup := by
    apply nodup_flatMap_disj _ (nodup_allVecs r)
    · intro y _
      exact nodup_map_inj (fun M => (y, M)) (nodup_allMats r (c - 1)) fun _ _ _ _ h => (Prod.mk.inj h).2
    · intro y1 _ y2 _ hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨M1, _, rfl⟩; rcases hz2 with ⟨M2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hsumP : sumList pairs (fun p => f (addCol0Mat hc p.1 p.2)) =
      sumList (allVecs r) (fun y => sumList (allMats r (c - 1)) (fun M => f (addCol0Mat hc y M))) := by
    dsimp only [pairs]
    rw [sumList_flatMap]
    apply sumList_congr; intro y _; rw [sumList_map]
  rw [← hsumP]
  symm
  apply sumList_bij pairs (allMats r c) (fun p => addCol0Mat hc p.1 p.2) f hndP (nodup_allMats r c)
  · intro _ _; exact mem_allMats r c _
  · intro A _
    refine ⟨(col0Mat hc A, restColsMat hc A), ?_, (mat_eq_addCol0Mat hc A).symm⟩
    rw [List.mem_flatMap]
    exact ⟨col0Mat hc A, mem_allVecs r _, List.mem_map.mpr ⟨restColsMat hc A, mem_allMats r (c - 1) _, rfl⟩⟩
  · intro p1 _ p2 _ heq
    have h := (addCol0Mat_eq_iff hc p1.1 p2.1 p1.2 p2.2).mp heq
    rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩
    exact Prod.ext h.1 h.2

private theorem length_filter_vecDot (d : Nat) (a : Vec d) :
    ((allVecs d).filter (fun x => vecDot x a)).length =
    if a = vecZero d then 0 else 2 ^ (d - 1) := by
  by_cases ha : a = vecZero d
  · subst ha
    simp only [↓reduceIte]
    have hem : (allVecs d).filter (fun x => vecDot x (vecZero d)) = [] := by
      have hfilt : ∀ l : List (Vec d), (∀ x ∈ l, vecDot x (vecZero d) = false) →
          l.filter (fun x => vecDot x (vecZero d)) = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x rest ih =>
            simp only [List.filter, hl x (.head _)]
            exact ih (fun y hy => hl y (.tail _ hy))
      exact hfilt (allVecs d) (fun x _ => vecDot_zero_right x)
    rw [hem]; rfl
  · simp only [ha, ↓reduceIte]
    rcases exists_ne_zero_of_vec_ne ha with ⟨i0, hi0⟩
    let tr := (allVecs d).filter (fun x => vecDot x a)
    let fl := (allVecs d).filter (fun x => !(vecDot x a))
    let flip : Vec d → Vec d := fun x => vecAdd x (basisVec d i0.val)
    have hflip_dot : ∀ x, vecDot (flip x) a = !(vecDot x a) := by
      intro x
      dsimp only [flip]
      rw [vecDot_add_left, vecDot_basis_left i0 a, hi0]
      cases vecDot x a <;> rfl
    have heq : tr.length = fl.length := by
      apply length_bij tr fl flip (nodup_filter _ (nodup_allVecs d)) (nodup_filter _ (nodup_allVecs d))
      · intro x hx
        have hxt : vecDot x a = true := (List.mem_filter.mp hx).2
        refine List.mem_filter.mpr ⟨mem_allVecs d _, ?_⟩
        rw [hflip_dot x, hxt]; rfl
      · intro y hy
        have hyf : !(vecDot y a) = true := (List.mem_filter.mp hy).2
        refine ⟨flip y, List.mem_filter.mpr ⟨mem_allVecs d _, ?_⟩, ?_⟩
        · cases hvy : vecDot y a
          · rw [hflip_dot y, hvy]; rfl
          · rw [hvy] at hyf; cases hyf
        · dsimp only [flip]; rw [vecAdd_assoc, vecAdd_self, vecAdd_zero]
      · intro x1 _ x2 _ heq'
        have h' := congrArg flip heq'
        dsimp only [flip] at h'
        simpa [vecAdd_assoc, vecAdd_self, vecAdd_zero] using h'
    have hsplit := length_filter_split (allVecs d) (fun x => vecDot x a)
    rw [length_allVecs, ← heq] at hsplit
    have hd1 : 1 ≤ d := by
      have : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt
      exact this
    have hsucc : (d - 1).succ = d := by omega
    have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
      rw [← Nat.mul_two, ← Nat.pow_succ, hsucc]
    rw [hpow] at hsplit
    dsimp only [tr] at hsplit
    omega

private theorem count_matMulVec_eq_u {d r : Nat} (y : Vec r) (hy : y ≠ vecZero r) (u : Vec d) :
    ((allMats d r).filter (fun B => decide (matMulVec B y = u))).length * 2 ^ d = 2 ^ (d * r) := by
  rcases exists_ne_zero_of_vec_ne hy with ⟨j0, hj0⟩
  let addCol : Vec d → Mat d r → Mat d r := fun v B i j =>
    if j = j0 then xor (B i j) (v i) else B i j
  have hadd_mul : ∀ v B, matMulVec (addCol v B) y = vecAdd (matMulVec B y) v := by
    intro v B
    funext i
    have hx : addCol v B i = vecAdd (B i) (fun j => if j = j0 then v i else false) := by
      funext j
      by_cases hj : j = j0
      · simp [addCol, vecAdd, hj]
      · simp [addCol, vecAdd, hj]
    change vecDot (addCol v B i) y = xor (vecDot (B i) y) (v i)
    rw [hx, vecDot_add_left]
    congr 1
    have hbasis : (fun j : Fin r => if j = j0 then v i else false) =
        (if v i then basisVec r j0.val else vecZero r) := by
      funext j
      by_cases hj : j = j0
      · subst hj; cases v i <;> simp [basisVec, vecZero]
      · have hval : j.val ≠ j0.val := fun h => hj (Fin.ext h)
        cases v i <;> simp [basisVec, vecZero, hj, hval]
    rw [hbasis]
    cases hvi : v i
    · exact vecDot_zero_left y
    · simp only [↓reduceIte, vecDot_basis_left j0 y, hj0]
  have hadd_inv : ∀ v1 v2 B, addCol v1 (addCol v2 B) = addCol (vecAdd v1 v2) B := by
    intro v1 v2 B
    funext i j
    by_cases hj : j = j0
    · simp only [addCol, vecAdd, hj, ↓reduceIte]
      cases v1 i <;> cases v2 i <;> cases B i j0 <;> rfl
    · simp [addCol, hj]
  have hadd_zero : ∀ B, addCol (vecZero d) B = B := by
    intro B; funext i j; by_cases hj : j = j0 <;> simp [addCol, vecZero, hj]
  let fib := (allMats d r).filter (fun B => decide (matMulVec B y = u))
  let pairs := fib.flatMap (fun B => (allVecs d).map (fun v => (B, v)))
  have hndP : pairs.Nodup := by
    apply nodup_flatMap_disj _ (nodup_filter _ (nodup_allMats d r))
    · intro B _; exact nodup_map_inj (fun v => (B, v)) (nodup_allVecs d) fun _ _ _ _ h => (Prod.mk.inj h).2
    · intro B1 _ B2 _ hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨v1, _, rfl⟩; rcases hz2 with ⟨v2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hlenP : pairs.length = fib.length * 2 ^ d := by
    rw [← length_allVecs d]
    apply length_flatMap_const fib _ (allVecs d).length
    intro _ _; simp [List.length_map]
  rw [← hlenP, ← length_allMats d r]
  apply length_bij pairs (allMats d r) (fun p => addCol (vecAdd p.2 u) p.1) hndP (nodup_allMats d r)
  · intro _ _; exact mem_allMats d r _
  · intro B _
    let v := matMulVec B y
    let B0 := addCol (vecAdd v u) B
    have hB0 : matMulVec B0 y = u := by
      dsimp only [B0]; rw [hadd_mul]; change vecAdd v (vecAdd v u) = u
      rw [← vecAdd_assoc, vecAdd_self, vecZero_add]
    refine ⟨(B0, v), ?_, ?_⟩
    · rw [List.mem_flatMap]
      exact ⟨B0, List.mem_filter.mpr ⟨mem_allMats d r _, decide_eq_true_eq.mpr hB0⟩,
        List.mem_map.mpr ⟨v, mem_allVecs d _, rfl⟩⟩
    · simp only; dsimp only [B0]; rw [hadd_inv, vecAdd_self, hadd_zero]
  · intro p1 hp1 p2 hp2 heq
    rw [List.mem_flatMap] at hp1 hp2
    rcases hp1 with ⟨B1, hB1, hv1⟩
    rcases List.mem_map.mp hv1 with ⟨v1, _, rfl⟩
    rcases hp2 with ⟨B2, hB2, hv2⟩
    rcases List.mem_map.mp hv2 with ⟨v2, _, rfl⟩
    have hm1 : matMulVec B1 y = u := of_decide_eq_true (List.mem_filter.mp hB1).2
    have hm2 : matMulVec B2 y = u := of_decide_eq_true (List.mem_filter.mp hB2).2
    have hmul := congrArg (fun M => matMulVec M y) heq
    have hv_eq : v1 = v2 := by
      have h1 : vecAdd u (vecAdd v1 u) = v1 := by
        rw [vecAdd_comm v1 u, ← vecAdd_assoc, vecAdd_self, vecZero_add]
      have h2 : vecAdd u (vecAdd v2 u) = v2 := by
        rw [vecAdd_comm v2 u, ← vecAdd_assoc, vecAdd_self, vecZero_add]
      simpa [hadd_mul, hm1, hm2, h1, h2] using hmul
    subst hv_eq
    have h' := congrArg (addCol (vecAdd v1 u)) heq
    simp only [hadd_inv, vecAdd_self, hadd_zero] at h'
    subst h'
    rfl

private theorem u2lu1_hits_e0_step1 (d r : Nat) (hd : 1 ≤ d) :
    u2lu1HitsE0Count d r =
    (allUT (d + r - 1)).length * 2 ^ (d - 1) *
      sumList (allUT (d + r)) (fun U2 => sumList (allLT (d + r)) (fun L =>
        if col0Mat (Nat.le_trans hd (Nat.le_add_right d r)) (topRows d r (matMul U2 L)) = vecZero d
        then 0 else 1)) := by
  let m := d + r
  have hm : 1 ≤ m := Nat.le_trans hd (Nat.le_add_right d r)
  have hU1_step : ∀ U2 ∈ allUT m, ∀ L ∈ allLT m,
      sumList (allUT m) (fun U1 =>
        if inRowSpanB (topRows d r (matMul (matMul U2 L) U1)) (basisVec m 0) then 1 else 0) =
      (allUT (m - 1)).length *
        (if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 2 ^ (d - 1)) := by
    intro U2 hU2 L hL
    let A := topRows d r (matMul U2 L)
    have hA : FullRank A := by
      have hFR := u2lu1_fullRank d r U2 L (idMat m) ((mem_allUT m U2).mp hU2) ((mem_allLT m L).mp hL)
        (fun i j => ⟨fun h => by simp [idMat, Nat.ne_of_gt h], fun h => by simp [idMat, h]⟩)
      rw [matMul_id_right] at hFR
      exact hFR
    have hinv_bij : sumList (allUT m) (fun U1 =>
          if inRowSpanB (matMul A U1) (basisVec m 0) then 1 else 0) =
        sumList (allUT m) (fun V =>
          if inRowSpanB A (vecMulMat (basisVec m 0) V) then 1 else 0) := by
      have h1 : sumList (allUT m) (fun V =>
            if inRowSpanB (matMul A (invUT V)) (basisVec m 0) then 1 else 0) =
          sumList (allUT m) (fun U1 =>
            if inRowSpanB (matMul A U1) (basisVec m 0) then 1 else 0) := by
        apply sumList_bij (allUT m) (allUT m) invUT
          (fun U1 => if inRowSpanB (matMul A U1) (basisVec m 0) then 1 else 0)
          (nodup_allUT m) (nodup_allUT m)
        · intro V hV; exact (mem_allUT m _).mpr (isUnitUpper_invUT V ((mem_allUT m V).mp hV))
        · intro U1 hU1
          exact ⟨invUT U1, (mem_allUT m _).mpr (isUnitUpper_invUT U1 ((mem_allUT m U1).mp hU1)),
            (invUT_mul U1 ((mem_allUT m U1).mp hU1)).2⟩
        · intro V1 hV1 V2 hV2 heq
          have h1' := (invUT_mul V1 ((mem_allUT m V1).mp hV1)).2
          have h2' := (invUT_mul V2 ((mem_allUT m V2).mp hV2)).2
          rw [← h1', ← h2', heq]
      rw [← h1]
      apply sumList_congr; intro V hV
      have hVm := (mem_allUT m V).mp hV
      have hV1 := mul_invUT V hVm
      have hV2 := (invUT_mul V hVm).1
      have hiff : InRowSpan (matMul A (invUT V)) (basisVec m 0) ↔
          InRowSpan A (vecMulMat (basisVec m 0) V) := by
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨x, ?_⟩
          have h' := congrArg (fun w => vecMulMat w V) hx
          simpa [vecMulMat_assoc, matMul_assoc, hV2, matMul_id_right] using h'
        · rintro ⟨x, hx⟩
          refine ⟨x, ?_⟩
          have h' := congrArg (fun w => vecMulMat w (invUT V)) hx
          simpa [vecMulMat_assoc, matMul_assoc, hV1, matMul_id_right, vecMulMat_id] using h'
      cases hb1 : inRowSpanB (matMul A (invUT V)) (basisVec m 0)
      · cases hb2 : inRowSpanB A (vecMulMat (basisVec m 0) V)
        · rfl
        · exact absurd (hiff.mpr ((inRowSpanB_iff _ _).mp hb2)) (fun hc => by
            rw [(inRowSpanB_iff _ _).mpr hc] at hb1; cases hb1)
      · cases hb2 : inRowSpanB A (vecMulMat (basisVec m 0) V)
        · exact absurd (hiff.mp ((inRowSpanB_iff _ _).mp hb1)) (fun hc => by
            rw [(inRowSpanB_iff _ _).mpr hc] at hb2; cases hb2)
        · rfl
    have hV_peel : sumList (allUT m) (fun V =>
          if inRowSpanB A (vecMulMat (basisVec m 0) V) then 1 else 0) =
        (allUT (m - 1)).length * sumList (allVecs (m - 1)) (fun v =>
          if inRowSpanB A (cons0Vec hm true v) then 1 else 0) := by
      rw [sumList_allUT_peel0 hm]
      have hcon : sumList (allVecs (m - 1)) (fun v => sumList (allUT (m - 1)) (fun W =>
            if inRowSpanB A (vecMulMat (basisVec m 0) (buildUT0 hm v W)) then 1 else 0)) =
          sumList (allVecs (m - 1)) (fun v => (allUT (m - 1)).length *
            (if inRowSpanB A (cons0Vec hm true v) then 1 else 0)) := by
        apply sumList_congr; intro v _
        rw [sumList_congr (allUT (m - 1)) _ (fun _ => if inRowSpanB A (cons0Vec hm true v) then 1 else 0)
          (fun W _ => by rw [vecMulMat_basis0_buildUT0 hm v W])]
        exact sumList_const _ _
      rw [hcon, sumList_mul_left]
    have hcount_v : sumList (allVecs (m - 1)) (fun v => if inRowSpanB A (cons0Vec hm true v) then 1 else 0) =
        ((allVecs d).filter (fun x => vecDot x (col0Mat hm A))).length := by
      let lhsF := (allVecs (m - 1)).filter (fun v => inRowSpanB A (cons0Vec hm true v))
      let rhsF := (allVecs d).filter (fun x => vecDot x (col0Mat hm A))
      have hlhs : sumList (allVecs (m - 1)) (fun v => if inRowSpanB A (cons0Vec hm true v) then 1 else 0) =
          lhsF.length := by
        have hf := sumList_filter_eq_sumList_ite (allVecs (m - 1)) (fun v => inRowSpanB A (cons0Vec hm true v)) (fun _ => 1)
        rw [sumList_const] at hf
        simpa [Nat.mul_one] using hf.symm
      rw [hlhs]
      symm
      apply length_bij rhsF lhsF (fun x => tail0Vec hm (vecMulMat x A))
        (nodup_filter _ (nodup_allVecs d)) (nodup_filter _ (nodup_allVecs (m - 1)))
      · intro x hx
        have hxd : vecDot x (col0Mat hm A) = true := (List.mem_filter.mp hx).2
        have hx0 : vecMulMat x A ⟨0, hm⟩ = true := hxd
        refine List.mem_filter.mpr ⟨mem_allVecs (m - 1) _, (inRowSpanB_iff A _).mpr ⟨x, ?_⟩⟩
        rw [← hx0]; exact vec_eq_cons0Vec hm (vecMulMat x A)
      · intro v hv
        rcases (inRowSpanB_iff A _).mp (List.mem_filter.mp hv).2 with ⟨x, hx⟩
        have hx0 : vecMulMat x A ⟨0, hm⟩ = true := by rw [hx]; simp [cons0Vec]
        refine ⟨x, List.mem_filter.mpr ⟨mem_allVecs d x, ?_⟩, ?_⟩
        · exact hx0
        · funext ⟨i, hi⟩
          have heq := congrFun hx ⟨i + 1, by omega⟩
          have hne : i + 1 ≠ 0 := by omega
          simpa [tail0Vec, cons0Vec, hne] using heq
      · intro x1 hx1 x2 hx2 heq
        have hx1_0 : vecMulMat x1 A ⟨0, hm⟩ = true := (List.mem_filter.mp hx1).2
        have hx2_0 : vecMulMat x2 A ⟨0, hm⟩ = true := (List.mem_filter.mp hx2).2
        have hmul : vecMulMat x1 A = vecMulMat x2 A := by
          rw [vec_eq_cons0Vec hm (vecMulMat x1 A), vec_eq_cons0Vec hm (vecMulMat x2 A), hx1_0, hx2_0, heq]
        have h0 : vecMulMat (vecAdd x1 x2) A = vecZero m := by
          rw [vecMulMat_add_left, hmul, vecAdd_self]
        have hzero := hA _ h0
        funext i
        simpa [vecAdd, vecZero, bool_xor_eq_false_iff] using congrFun hzero i
    have hdot := length_filter_vecDot d (col0Mat hm A)
    have htop : ∀ U1 : Mat m m, topRows d r (matMul (matMul U2 L) U1) = matMul A U1 := fun _ => rfl
    simp only [htop]
    rw [hinv_bij, hV_peel, hcount_v, hdot]
  unfold u2lu1HitsE0Count
  have hS1 : sumList (allUT m) (fun U2 => sumList (allLT m) (fun L =>
        sumList (allUT m) (fun U1 =>
          if inRowSpanB (topRows d r (matMul (matMul U2 L) U1)) (basisVec m 0) then 1 else 0))) =
      sumList (allUT m) (fun U2 => sumList (allLT m) (fun L =>
        (allUT (m - 1)).length *
          (if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 2 ^ (d - 1)))) := by
    apply sumList_congr; intro U2 hU2
    apply sumList_congr; intro L hL
    exact hU1_step U2 hU2 L hL
  rw [hS1]
  have hS2 : sumList (allUT m) (fun U2 => sumList (allLT m) (fun L =>
        (allUT (m - 1)).length *
          (if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 2 ^ (d - 1)))) =
      (allUT (m - 1)).length * 2 ^ (d - 1) *
        sumList (allUT m) (fun U2 => sumList (allLT m) (fun L =>
          if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 1)) := by
    rw [← sumList_mul_left]
    apply sumList_congr; intro U2 _
    rw [← sumList_mul_left]
    apply sumList_congr; intro L _
    split <;> simp
  exact hS2

private theorem triCount_pred_add {n : Nat} (hn : 1 ≤ n) :
    triCount (n - 1) + (n - 1) = triCount n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [triCount]

private theorem col0Mat_hcat_matAdd {d r : Nat} (hd : 1 ≤ d)
    (T2 : Mat d d) (L11 : Mat d d) (B : Mat d r) (L21 : Mat r d) (M2 : Mat d r) :
    col0Mat (Nat.le_trans hd (Nat.le_add_right d r))
      (hcatMat (matAdd (matMul T2 L11) (matMul B L21)) M2) =
    vecAdd (matMulVec T2 (col0Mat hd L11)) (matMulVec B (col0Mat hd L21)) := by
  funext i
  have hd0 : 0 < d := hd
  simp only [col0Mat, hcatMat, hcatVec, hd0, ↓reduceDIte, matAdd, vecAdd]
  rfl

private theorem col0_count_zero (d r : Nat) (hd : 1 ≤ d) :
    sumList (allUT (d + r)) (fun U2 => sumList (allLT (d + r)) (fun L =>
      if col0Mat (Nat.le_trans hd (Nat.le_add_right d r)) (topRows d r (matMul U2 L)) = vecZero d
      then 1 else 0)) * 2 ^ (d + r) =
    (allUT (d + r)).length * (allLT (d + r)).length * (2 ^ r - 1) := by
  have hm : 1 ≤ d + r := Nat.le_trans hd (Nat.le_add_right d r)
  have hrew : sumList (allUT (d + r)) (fun U2 => sumList (allLT (d + r)) (fun L =>
        if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 1 else 0)) =
      (allUT r).length * (allLT r).length * (allLT (d - 1)).length * (allMats r (d - 1)).length *
        sumList (allUT d) (fun T2 => sumList (allVecs (d - 1)) (fun x =>
          sumList (allVecs r) (fun y =>
            sumList (allMats d r) (fun B =>
              if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)))) := by
    rw [sumList_allUT_block]
    have hsw : sumList (allUT d) (fun T2 => sumList (allMats d r) (fun B =>
          sumList (allUT r) (fun U22 => sumList (allLT (d + r)) (fun L =>
            if col0Mat hm (topRows d r (matMul (joinUT T2 B U22) L)) = vecZero d then 1 else 0)))) =
        sumList (allUT d) (fun T2 => sumList (allUT r) (fun U22 => sumList (allLT r) (fun L22 =>
          sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
            sumList (allMats d r) (fun B =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))))) := by
      apply sumList_congr; intro T2 _
      rw [sumList_swap]
      apply sumList_congr; intro U22 _
      have hL : sumList (allMats d r) (fun B => sumList (allLT (d + r)) (fun L =>
            if col0Mat hm (topRows d r (matMul (joinUT T2 B U22) L)) = vecZero d then 1 else 0)) =
          sumList (allMats d r) (fun B => sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
            sumList (allLT r) (fun L22 =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) := by
        apply sumList_congr; intro B _
        rw [sumList_allLT_block]
        apply sumList_congr; intro L11 _
        apply sumList_congr; intro L21 _
        apply sumList_congr; intro L22 _
        rw [topRows_joinUT_joinLT, col0Mat_hcat_matAdd hd]
        have hEq : (vecAdd (matMulVec T2 (col0Mat hd L11)) (matMulVec B (col0Mat hd L21)) = vecZero d) ↔
            (matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11)) := by
          constructor
          · intro h
            have h' := congrArg (vecAdd (matMulVec T2 (col0Mat hd L11))) h
            simpa [← vecAdd_assoc, vecAdd_self, vecZero_add, vecAdd_zero] using h'
          · intro h; rw [h, vecAdd_self]
        by_cases h1 : vecAdd (matMulVec T2 (col0Mat hd L11)) (matMulVec B (col0Mat hd L21)) = vecZero d
        · simp only [hEq.mp h1, vecAdd_self, ↓reduceIte]
        · have h2 : matMulVec B (col0Mat hd L21) ≠ matMulVec T2 (col0Mat hd L11) := fun hc => h1 (hEq.mpr hc)
          simp only [h1, h2, ↓reduceIte]
      rw [hL, sumList_swap]
      have hsw1 : sumList (allLT d) (fun L11 => sumList (allMats d r) (fun B =>
            sumList (allMats r d) (fun L21 => sumList (allLT r) (fun L22 =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) =
          sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
            sumList (allLT r) (fun L22 => sumList (allMats d r) (fun B =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) := by
        apply sumList_congr; intro L11 _
        rw [sumList_swap]
        apply sumList_congr; intro L21 _
        exact sumList_swap _ _ _
      rw [hsw1]
      have hsw2 : sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
            sumList (allLT r) (fun L22 => sumList (allMats d r) (fun B =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) =
          sumList (allLT r) (fun L22 => sumList (allLT d) (fun L11 =>
            sumList (allMats r d) (fun L21 => sumList (allMats d r) (fun B =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) := by
        have hs1 : sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
              sumList (allLT r) (fun L22 => sumList (allMats d r) (fun B =>
                if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) =
            sumList (allLT d) (fun L11 => sumList (allLT r) (fun L22 =>
              sumList (allMats r d) (fun L21 => sumList (allMats d r) (fun B =>
                if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0)))) := by
          apply sumList_congr; intro L11 _
          exact sumList_swap _ _ _
        rw [hs1]
        exact sumList_swap _ _ _
      exact hsw2
    rw [hsw]
    have hpeel : ∀ T2 ∈ allUT d,
        sumList (allUT r) (fun _ => sumList (allLT r) (fun _ =>
          sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
            sumList (allMats d r) (fun B =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0))))) =
        (allUT r).length * (allLT r).length * (allLT (d - 1)).length * (allMats r (d - 1)).length *
          sumList (allVecs (d - 1)) (fun x => sumList (allVecs r) (fun y =>
            sumList (allMats d r) (fun B =>
              if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0))) := by
      intro T2 _
      rw [sumList_const, sumList_const]
      have hL11 : sumList (allLT d) (fun L11 => sumList (allMats r d) (fun L21 =>
            sumList (allMats d r) (fun B =>
              if matMulVec B (col0Mat hd L21) = matMulVec T2 (col0Mat hd L11) then 1 else 0))) =
          (allLT (d - 1)).length * (allMats r (d - 1)).length *
            sumList (allVecs (d - 1)) (fun x => sumList (allVecs r) (fun y =>
              sumList (allMats d r) (fun B =>
                if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0))) := by
        rw [sumList_allLT_peel0 hd]
        have hcol1 : ∀ x, sumList (allLT (d - 1)) (fun L11' => sumList (allMats r d) (fun L21 =>
              sumList (allMats d r) (fun B =>
                if matMulVec B (col0Mat hd L21) =
                  matMulVec T2 (col0Mat hd (transpose (buildUT0 hd x (transpose L11')))) then 1 else 0))) =
            (allLT (d - 1)).length * (allMats r (d - 1)).length *
              sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
                if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) := by
          intro x
          have hL21 : sumList (allMats r d) (fun L21 => sumList (allMats d r) (fun B =>
                if matMulVec B (col0Mat hd L21) = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) =
              (allMats r (d - 1)).length *
                sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
                  if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) := by
            rw [sumList_allMats_peel0 hd]
            have hcon : sumList (allVecs r) (fun y => sumList (allMats r (d - 1)) (fun L21' => sumList (allMats d r) (fun B =>
                  if matMulVec B (col0Mat hd (addCol0Mat hd y L21')) = matMulVec T2 (cons0Vec hd true x) then 1 else 0))) =
                sumList (allVecs r) (fun y => (allMats r (d - 1)).length *
                  sumList (allMats d r) (fun B =>
                    if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) := by
              apply sumList_congr; intro y _
              have hc : sumList (allMats r (d - 1)) (fun L21' => sumList (allMats d r) (fun B =>
                    if matMulVec B (col0Mat hd (addCol0Mat hd y L21')) = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) =
                  sumList (allMats r (d - 1)) (fun _ => sumList (allMats d r) (fun B =>
                    if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) := by
                apply sumList_congr; intro L21' _
                have hc0 : col0Mat hd (addCol0Mat hd y L21') = y := by
                  funext i; simp [col0Mat, addCol0Mat]
                rw [hc0]
              rw [hc, sumList_const]
            rw [hcon, sumList_mul_left]
          have hL11c : sumList (allLT (d - 1)) (fun L11' => sumList (allMats r d) (fun L21 =>
                sumList (allMats d r) (fun B =>
                  if matMulVec B (col0Mat hd L21) =
                    matMulVec T2 (col0Mat hd (transpose (buildUT0 hd x (transpose L11')))) then 1 else 0))) =
              sumList (allLT (d - 1)) (fun _ =>
                (allMats r (d - 1)).length *
                  sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
                    if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0))) := by
            apply sumList_congr; intro L11' _
            have hc0 : col0Mat hd (transpose (buildUT0 hd x (transpose L11'))) = cons0Vec hd true x :=
              col0_transpose_buildUT0 hd x (transpose L11')
            rw [hc0, hL21]
          rw [hL11c, sumList_const, Nat.mul_assoc]
        rw [sumList_congr (allVecs (d - 1)) _ _ (fun x _ => hcol1 x), sumList_mul_left]
      rw [hL11]
      ac_rfl
    rw [sumList_congr (allUT d) _ _ hpeel, sumList_mul_left]
  rw [hrew]
  have hinner_mul : ∀ T2 ∈ allUT d, ∀ x : Vec (d - 1),
      sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
        if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) * 2 ^ d =
      2 ^ (d * r) * (2 ^ r - 1) := by
    intro T2 hT2 x
    let u := matMulVec T2 (cons0Vec hd true x)
    have hT2ut : IsUnitUpper T2 := (mem_allUT d T2).mp hT2
    have hu : u ≠ vecZero d := by
      intro h0
      have hmul : matMulVec (invUT T2) u = vecZero d := by rw [h0, matMulVec_zero]
      have hinv : matMulVec (invUT T2) u = cons0Vec hd true x := by
        dsimp only [u]
        rw [← matMulVec_assoc, (invUT_mul T2 hT2ut).1, matMulVec_id]
      rw [hmul] at hinv
      have hbit := congrFun hinv ⟨0, hd⟩
      simp [cons0Vec, vecZero] at hbit
    rw [← sumList_mul_right]
    have hy_term : sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
          if matMulVec B y = u then 1 else 0) * 2 ^ d) =
        sumList (allVecs r) (fun y => if !decide (y = vecZero r) then 2 ^ (d * r) else 0) := by
      apply sumList_congr; intro y _
      by_cases hy : y = vecZero r
      · subst hy
        have hz : sumList (allMats d r) (fun B => if matMulVec B (vecZero r) = u then 1 else 0) = 0 := by
          have hc : sumList (allMats d r) (fun B => if matMulVec B (vecZero r) = u then 1 else 0) =
              sumList (allMats d r) (fun _ => 0) := by
            apply sumList_congr; intro B _
            rw [matMulVec_zero]
            have hne : vecZero d ≠ u := hu.symm
            simp [hne]
          rw [hc, sumList_const, Nat.mul_zero]
        simp [hz]
      · have hflt : sumList (allMats d r) (fun B => if matMulVec B y = u then 1 else 0) =
            ((allMats d r).filter (fun B => decide (matMulVec B y = u))).length := by
          have hf := sumList_filter_eq_sumList_ite (allMats d r) (fun B => decide (matMulVec B y = u)) (fun _ => 1)
          rw [sumList_const] at hf
          simpa [Nat.mul_one] using hf.symm
        rw [hflt, count_matMulVec_eq_u y hy u]
        simp [hy]
    rw [hy_term, ← sumList_filter_eq_sumList_ite, sumList_const]
    have hzero_len : ((allVecs r).filter (fun y => decide (y = vecZero r))).length = 1 := by
      symm
      apply length_bij [vecZero r] ((allVecs r).filter (fun y => decide (y = vecZero r))) id
        (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) (nodup_filter _ (nodup_allVecs r))
      · intro z hz
        rw [List.mem_singleton] at hz
        subst hz
        exact List.mem_filter.mpr ⟨mem_allVecs r _, by simp⟩
      · intro z hz
        have hze : z = vecZero r := of_decide_eq_true (List.mem_filter.mp hz).2
        exact ⟨vecZero r, List.mem_singleton.mpr rfl, hze.symm⟩
      · intro _ _ _ _ h; exact h
    have hsplit := length_filter_split (allVecs r) (fun y => decide (y = vecZero r))
    rw [length_allVecs, hzero_len] at hsplit
    have hnz_len : ((allVecs r).filter (fun y => !decide (y = vecZero r))).length = 2 ^ r - 1 := by omega
    rw [hnz_len, Nat.mul_comm]
  have houter_mul : sumList (allUT d) (fun T2 => sumList (allVecs (d - 1)) (fun x =>
        sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
          if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)))) * 2 ^ d =
      (allUT d).length * 2 ^ (d - 1) * (2 ^ (d * r) * (2 ^ r - 1)) := by
    rw [← sumList_mul_right]
    have h1 : sumList (allUT d) (fun T2 => sumList (allVecs (d - 1)) (fun x =>
          sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
            if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0))) * 2 ^ d) =
        sumList (allUT d) (fun _ => 2 ^ (d - 1) * (2 ^ (d * r) * (2 ^ r - 1))) := by
      apply sumList_congr; intro T2 hT2
      rw [← sumList_mul_right]
      have h2 : sumList (allVecs (d - 1)) (fun x =>
            sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
              if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)) * 2 ^ d) =
          sumList (allVecs (d - 1)) (fun _ => 2 ^ (d * r) * (2 ^ r - 1)) :=
        sumList_congr _ _ _ (fun x _ => hinner_mul T2 hT2 x)
      rw [h2, sumList_const, length_allVecs]
    rw [h1, sumList_const, Nat.mul_assoc]
  have hUTd : (allUT d).length = (allUT (d - 1)).length * 2 ^ (d - 1) := by
    rw [length_allUT, length_allUT, ← Nat.pow_add, triCount_pred_add hd]
  have hLTd : (allLT d).length = (allLT (d - 1)).length * 2 ^ (d - 1) := by
    rw [length_allLT, length_allLT, ← Nat.pow_add, triCount_pred_add hd]
  have hMrd : (allMats r d).length = (allMats r (d - 1)).length * 2 ^ r := by
    rw [length_allMats, length_allMats, ← Nat.pow_add]
    congr 1
    calc r * d = r * ((d - 1) + 1) := by rw [Nat.sub_add_cancel hd]
      _ = r * (d - 1) + r := Nat.mul_succ r (d - 1)
  have hUTdr : (allUT (d + r)).length = (allUT d).length * (allUT r).length * 2 ^ (d * r) := by
    rw [length_allUT, length_allUT, length_allUT, triCount_add, Nat.pow_add, Nat.pow_add]
  have hLTdr : (allLT (d + r)).length = (allLT d).length * (allLT r).length * 2 ^ (r * d) := by
    rw [length_allLT, length_allLT, length_allLT, triCount_add, Nat.pow_add, Nat.pow_add, Nat.mul_comm d r]
  have hMrd0 : (allMats r d).length = 2 ^ (r * d) := length_allMats r d
  calc
    ((allUT r).length * (allLT r).length * (allLT (d - 1)).length * (allMats r (d - 1)).length *
      sumList (allUT d) (fun T2 => sumList (allVecs (d - 1)) (fun x =>
        sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
          if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0))))) * 2 ^ (d + r)
      = ((allUT r).length * (allLT r).length * (allLT (d - 1)).length * (allMats r (d - 1)).length) *
          (sumList (allUT d) (fun T2 => sumList (allVecs (d - 1)) (fun x =>
            sumList (allVecs r) (fun y => sumList (allMats d r) (fun B =>
              if matMulVec B y = matMulVec T2 (cons0Vec hd true x) then 1 else 0)))) * 2 ^ d) * 2 ^ r := by
          rw [Nat.pow_add]; ac_rfl
    _ = ((allUT r).length * (allLT r).length * (allLT (d - 1)).length * (allMats r (d - 1)).length) *
          ((allUT d).length * 2 ^ (d - 1) * (2 ^ (d * r) * (2 ^ r - 1))) * 2 ^ r := by
          rw [houter_mul]
    _ = ((allUT d).length * (allUT r).length * 2 ^ (d * r)) *
          (((allLT (d - 1)).length * 2 ^ (d - 1)) * (allLT r).length * ((allMats r (d - 1)).length * 2 ^ r)) *
          (2 ^ r - 1) := by ac_rfl
    _ = (allUT (d + r)).length * (allLT (d + r)).length * (2 ^ r - 1) := by
          rw [← hLTd, ← hMrd, hMrd0, ← hUTdr, ← hLTdr]

theorem grassmann_u2lu1_pr_e0 (d r : Nat) (hd : 1 ≤ d) :
    u2lu1HitsE0Count d r * 2 ^ (2 * (d + r)) =
    (allUT (d + r)).length * (allLT (d + r)).length * (allUT (d + r)).length *
      (2 ^ (d + r) * (2 ^ d - 1) + 2 ^ d) := by
  let m := d + r
  have hm : 1 ≤ m := Nat.le_trans hd (Nat.le_add_right d r)
  let Sz := sumList (allUT m) (fun U2 => sumList (allLT m) (fun L =>
    if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 1 else 0))
  let Snz := sumList (allUT m) (fun U2 => sumList (allLT m) (fun L =>
    if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 1))
  have hsum : Sz + Snz = (allUT m).length * (allLT m).length := by
    dsimp only [Sz, Snz]
    rw [← sumList_add]
    have hrow : sumList (allUT m) (fun U2 =>
          sumList (allLT m) (fun L =>
            if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 1 else 0) +
          sumList (allLT m) (fun L =>
            if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 1)) =
        sumList (allUT m) (fun _ => (allLT m).length) := by
      apply sumList_congr; intro U2 _
      rw [← sumList_add]
      have h1 : sumList (allLT m) (fun L =>
            (if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 1 else 0) +
            (if col0Mat hm (topRows d r (matMul U2 L)) = vecZero d then 0 else 1)) =
          sumList (allLT m) (fun _ => 1) := by
        apply sumList_congr; intro L _
        split <;> simp
      rw [h1, sumList_const, Nat.mul_one]
    rw [hrow, sumList_const]
  have hSz : Sz * 2 ^ m = (allUT m).length * (allLT m).length * (2 ^ r - 1) :=
    col0_count_zero d r hd
  have hSnz : Snz * 2 ^ m = (allUT m).length * (allLT m).length * (2 ^ m - 2 ^ r + 1) := by
    have hmul := congrArg (· * 2 ^ m) hsum
    rw [Nat.add_mul, hSz] at hmul
    have hr1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hrm : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_add_left r d)
    have hdecomp : 2 ^ r - 1 + (2 ^ m - 2 ^ r + 1) = 2 ^ m := by omega
    have hadd : (allUT m).length * (allLT m).length * (2 ^ r - 1) +
        (allUT m).length * (allLT m).length * (2 ^ m - 2 ^ r + 1) =
        (allUT m).length * (allLT m).length * 2 ^ m := by
      rw [← Nat.mul_add, hdecomp]
    rw [← hadd] at hmul
    exact Nat.add_left_cancel hmul
  have hUTm : (allUT (m - 1)).length * 2 ^ (m - 1) = (allUT m).length := by
    rw [length_allUT, length_allUT, ← Nat.pow_add, triCount_pred_add hm]
  have h2m : 2 ^ (2 * m) = 2 ^ (m - 1) * 2 * 2 ^ m := by
    calc 2 ^ (2 * m) = 2 ^ ((m - 1 + 1) + m) := by congr 1; omega
      _ = 2 ^ (m - 1 + 1) * 2 ^ m := Nat.pow_add _ _ _
      _ = 2 ^ (m - 1) * 2 * 2 ^ m := by rw [Nat.pow_succ]
  have h2d : 2 * 2 ^ (d - 1) = 2 ^ d := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    congr 1; omega
  have hnum : 2 ^ d * (2 ^ m - 2 ^ r + 1) = 2 ^ m * (2 ^ d - 1) + 2 ^ d := by
    have hdr : 2 ^ d * 2 ^ r = 2 ^ m := (Nat.pow_add 2 d r).symm
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub_left_distrib, hdr, Nat.mul_sub_left_distrib,
        Nat.mul_one, Nat.mul_comm (2 ^ d) (2 ^ m)]
  calc
    u2lu1HitsE0Count d r * 2 ^ (2 * m)
      = ((allUT (m - 1)).length * 2 ^ (d - 1) * Snz) * (2 ^ (m - 1) * 2 * 2 ^ m) := by
          rw [u2lu1_hits_e0_step1 d r hd, h2m]
    _ = ((allUT (m - 1)).length * 2 ^ (m - 1)) * (Snz * 2 ^ m) * (2 * 2 ^ (d - 1)) := by ac_rfl
    _ = (allUT m).length * ((allUT m).length * (allLT m).length * (2 ^ m - 2 ^ r + 1)) * 2 ^ d := by
          rw [hUTm, hSnz, h2d]
    _ = (allUT m).length * (allLT m).length * (allUT m).length * (2 ^ d * (2 ^ m - 2 ^ r + 1)) := by ac_rfl
    _ = (allUT m).length * (allLT m).length * (allUT m).length * (2 ^ m * (2 ^ d - 1) + 2 ^ d) := by
          rw [hnum]

theorem grassmann_u2lu1_pr_e0_excess (d r : Nat) (hd : 1 ≤ d) :
    u2lu1HitsE0Count d r * 2 ^ (2 * (d + r)) -
      (allUT (d + r)).length * (allLT (d + r)).length * (allUT (d + r)).length *
        (2 ^ (d + r) * (2 ^ d - 1)) =
    (allUT (d + r)).length * (allLT (d + r)).length * (allUT (d + r)).length * 2 ^ d := by
  rw [grassmann_u2lu1_pr_e0 d r hd, Nat.mul_add, Nat.add_sub_cancel_left]

/-! ## Section 7: `m = 4, d = 2` Exact Kernel Check & `m = 173` Production Parameter Certificates -/

/-- Exact first-coordinate hitting probability at `m = 4, d = 2` (`r = 2`):
`Pr[e_0 ∈ F] = (2^2 - 1)/2^4 + 2^{2 - 8} = 52/256 = 13/64`, proven for the full formal model. -/
theorem u2lu1_pr_e0_m4_d2 :
    u2lu1HitsE0Count 2 2 * 256 =
      (allUT 4).length * (allLT 4).length * (allUT 4).length * 52 ∧
    u2lu1HitsE0Count 2 2 * 64 =
      (allUT 4).length * (allLT 4).length * (allUT 4).length * 13 := by
  have h0 := grassmann_u2lu1_pr_e0 2 2 (by decide)
  rw [show (2 + 2 : Nat) = 4 from rfl,
      show 2 ^ (2 * 4) = 256 from by decide,
      show 2 ^ 4 * (2 ^ 2 - 1) + 2 ^ 2 = 52 from by decide] at h0
  refine ⟨h0, ?_⟩
  have hmul : u2lu1HitsE0Count 2 2 * 64 * 4 =
      (allUT 4).length * (allLT 4).length * (allUT 4).length * 13 * 4 := by
    calc u2lu1HitsE0Count 2 2 * 64 * 4
      _ = u2lu1HitsE0Count 2 2 * 256 := by rw [Nat.mul_assoc, show (64 * 4 : Nat) = 256 from rfl]
      _ = (allUT 4).length * (allLT 4).length * (allUT 4).length * 52 := h0
      _ = (allUT 4).length * (allLT 4).length * (allUT 4).length * 13 * 4 := by
          rw [← show (13 * 4 : Nat) = 52 from rfl, ← Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hmul

theorem u2lu1_pr_e0_m4_d2_excess :
    u2lu1HitsE0Count 2 2 * 256 -
      (allUT 4).length * (allLT 4).length * (allUT 4).length * 48 =
    (allUT 4).length * (allLT 4).length * (allUT 4).length * 4 := by
  have h0 := grassmann_u2lu1_pr_e0_excess 2 2 (by decide)
  rw [show (2 + 2 : Nat) = 4 from rfl,
      show 2 ^ (2 * 4) = 256 from by decide,
      show 2 ^ 4 * (2 ^ 2 - 1) = 48 from by decide,
      show (2 ^ 2 : Nat) = 4 from rfl] at h0
  exact h0

/-- Analytic `U_2 L U_1` TV upper bound at `m = 4, d = 2`:
`Δ(D_2, U_2) ≤ 1 - (1 - 2^{-2})(1 - 2^{-1}) = 1 - 6/16 = 5/8`. -/
theorem u2lu1_tv_m4_d2_analytic :
    let Gr := grReps 2 4
    let Wtot := 2 ^ (3 * triCount 4)
    tvSum Gr (u2lu1SubspaceCount 2 2) (fun _ => 1) Wtot Gr.length * 8 ≤
      2 * Wtot * Gr.length * 5 := by
  dsimp only
  let Gr := grReps 2 4
  let Wtot := 2 ^ (3 * triCount 4)
  have h := (grassmann_u2lu1_tv_bound 2 2 (by decide) (by decide)).1
  simp only [show (2 + 2 : Nat) = 4 from rfl] at h
  rw [show (2 ^ (2 * 2) : Nat) = 16 from by decide,
      show fullRankCount 2 2 = 6 from by decide,
      show (16 - 6 : Nat) = 10 from by decide] at h
  change tvSum Gr (u2lu1SubspaceCount 2 2) (fun _ => 1) Wtot Gr.length * 8 ≤ 2 * Wtot * Gr.length * 5
  have hmul : tvSum Gr (u2lu1SubspaceCount 2 2) (fun _ => 1) Wtot Gr.length * 8 * 2 ≤
      2 * Wtot * Gr.length * 5 * 2 := by
    calc tvSum Gr (u2lu1SubspaceCount 2 2) (fun _ => 1) Wtot Gr.length * 8 * 2
      _ = tvSum Gr (u2lu1SubspaceCount 2 2) (fun _ => 1) Wtot Gr.length * 16 := by
          rw [Nat.mul_assoc, show (8 * 2 : Nat) = 16 from rfl]
      _ ≤ 2 * Wtot * Gr.length * 10 := h
      _ = 2 * Wtot * Gr.length * 5 * 2 := by
          rw [← show (5 * 2 : Nat) = 10 from rfl, ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul (by decide : 0 < 2)

private def min3Nat (x y z : Nat) : Nat :=
  let m := if x ≤ y then x else y
  if m ≤ z then m else z

private def mid3Nat (x y z : Nat) : Nat :=
  if x ≤ y then
    if y ≤ z then y else if x ≤ z then z else x
  else
    if x ≤ z then x else if y ≤ z then z else y

/-- Canonical key `(a <<< 4) ||| b` of a 2D subspace of `𝔽_2^4` spanned by `r0 ≠ 0, r1 ≠ 0, r0 ≠ r1`,
where `a < b` are the two smallest nonzero vectors in `{r0, r1, r0 ^^^ r1}`.
Since `e_0 = 1` is the smallest nonzero vector in `{1..15}`, `e_0 ∈ F` iff `a = 1`. -/
private def canon2Key4 (r0 r1 : Nat) : Nat :=
  let c := r0 ^^^ r1
  let a := min3Nat r0 r1 c
  let b := mid3Nat r0 r1 c
  (a <<< 4) ||| b

private def vecMul4 (v : Nat) (r0 r1 r2 r3 : Nat) : Nat :=
  (if (v &&& 1) != 0 then r0 else 0) ^^^
  (if (v &&& 2) != 0 then r1 else 0) ^^^
  (if (v &&& 4) != 0 then r2 else 0) ^^^
  (if (v &&& 8) != 0 then r3 else 0)

private def gr24Keys : List Nat :=
  ((List.range 15).flatMap (fun i =>
    let r0 := i + 1
    (List.range 15).filterMap (fun j =>
      let r1 := j + 1
      if r0 < r1 then some (canon2Key4 r0 r1) else none))).eraseDups

private inductive Trie256 where
  | empty : Trie256
  | leaf : Nat → Trie256
  | node : Trie256 → Trie256 → Trie256

private def trieAdd : Nat → Nat → Nat → Trie256 → Trie256
  | 0, _, delta, .empty => .leaf delta
  | 0, _, delta, .leaf v => .leaf (v + delta)
  | 0, _, delta, .node l _ => .node l (.leaf delta) -- unreachable at depth 8
  | b + 1, k, delta, .empty =>
      if (k >>> b) &&& 1 == 0 then .node (trieAdd b k delta .empty) .empty
      else .node .empty (trieAdd b k delta .empty)
  | b + 1, k, delta, .leaf v =>
      if (k >>> b) &&& 1 == 0 then .node (trieAdd b k delta (.leaf v)) .empty
      else .node .empty (trieAdd b k delta (.leaf v))
  | b + 1, k, delta, .node l r =>
      if (k >>> b) &&& 1 == 0 then .node (trieAdd b k delta l) r
      else .node l (trieAdd b k delta r)

private def trieGet : Nat → Nat → Trie256 → Nat
  | _, _, .empty => 0
  | _, _, .leaf v => v
  | 0, _, .node _ _ => 0
  | b + 1, k, .node l r =>
      if (k >>> b) &&& 1 == 0 then trieGet b k l else trieGet b k r

private def foldRange (n : Nat) (init : α) (f : Nat → α → α) : α :=
  let rec go (i : Nat) (acc : α) : α :=
    match i with
    | 0 => acc
    | j + 1 => go j (f j acc)
  go n init

private def u2lu1Top2Trie : Trie256 :=
  foldRange 32 .empty fun b2 acc1 =>
    let u0 := 1 ||| ((b2 &&& 1) <<< 1) ||| (((b2 >>> 1) &&& 1) <<< 2) ||| (((b2 >>> 2) &&& 1) <<< 3)
    let u1 := 2 ||| (((b2 >>> 3) &&& 1) <<< 2) ||| (((b2 >>> 4) &&& 1) <<< 3)
    foldRange 64 acc1 fun bL acc2 =>
      let l0 := 1
      let l1 := (bL &&& 1) ||| 2
      let l2 := ((bL >>> 1) &&& 1) ||| (((bL >>> 2) &&& 1) <<< 1) ||| 4
      let l3 := ((bL >>> 3) &&& 1) ||| (((bL >>> 4) &&& 1) <<< 1) ||| (((bL >>> 5) &&& 1) <<< 2) ||| 8
      let nr0 := vecMul4 u0 l0 l1 l2 l3
      let nr1 := vecMul4 u1 l0 l1 l2 l3
      trieAdd 8 (canon2Key4 nr0 nr1) 1 acc2

private def u2lu1DistM4D2Trie : Trie256 :=
  let topT := u2lu1Top2Trie
  gr24Keys.foldl (fun acc1 k =>
    let c := trieGet 8 k topT
    if c == 0 then acc1
    else
      let a := k >>> 4
      let b := k &&& 15
      foldRange 64 acc1 fun b1 acc2 =>
        let v0 := 1 ||| ((b1 &&& 1) <<< 1) ||| (((b1 >>> 1) &&& 1) <<< 2) ||| (((b1 >>> 2) &&& 1) <<< 3)
        let v1 := 2 ||| (((b1 >>> 3) &&& 1) <<< 2) ||| (((b1 >>> 4) &&& 1) <<< 3)
        let v2 := 4 ||| (((b1 >>> 5) &&& 1) <<< 3)
        let v3 := 8
        let a' := vecMul4 a v0 v1 v2 v3
        let b' := vecMul4 b v0 v1 v2 v3
        trieAdd 8 (canon2Key4 a' b') (2 * c) acc2) .empty

private def u2lu1DistM4D2Summary : Nat × Nat × Nat × Nat :=
  let d := u2lu1DistM4D2Trie
  let tot := gr24Keys.foldl (fun acc k => acc + trieGet 8 k d) 0
  let hits := gr24Keys.foldl (fun acc k => if k >>> 4 == 1 then acc + trieGet 8 k d else acc) 0
  let l1 := gr24Keys.foldl (fun acc k =>
    let x := 35 * trieGet 8 k d
    acc + (if x ≥ tot then x - tot else tot - x)) 0
  (gr24Keys.length, tot, hits, l1)

/-- Exhaustive kernel `decide` audit on `𝔽_2^4` (`Gr(2,4)`):
- `|Gr(2,4)| = 35`, total `(U_2, L, U_1)` triples `= 2^{18} = 262,144`,
- `e_0`-hits `= 53,248`, exact `Pr[e_0 ∈ F] = 53,248 / 262,144 = 13 / 64`,
- exact TV numerator `sum_F |35 * c_F - 2^{18}| = 499,712`, so `Δ(D_2, U_2) = 499,712 / (2 * 35 * 262,144) = 61 / 2240 ≤ 5 / 8`. -/
theorem u2lu1_m4_d2_exhaustive_decide :
    u2lu1DistM4D2Summary = (35, 262144, 53248, 499712) ∧
    53248 * 64 = 13 * 262144 ∧
    499712 * 2240 = 61 * (2 * 35 * 262144) ∧
    499712 * 8 ≤ 5 * (2 * 35 * 262144) := by
  decide +kernel

/-! ### Production-Parameter Certificates (`m = 173`, `d ∈ {9, 8, 11}`) -/

private theorem mul_lt_mul_strict {a b c d : Nat} (h1 : a < b) (h2 : c < d) : a * c < b * d := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le c) h2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h2)) (Nat.mul_lt_mul_of_pos_right h1 hd)

private theorem pow_lt_pow_of_scaled (a b c d k : Nat) (hk : 1 ≤ k) (h : a * d < b * c) :
    a ^ k * d ^ k < b ^ k * c ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using h
      · have ih' := ih (Nat.pos_of_ne_zero hk0)
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
        have heq1 : a ^ k * a * (d ^ k * d) = (a ^ k * d ^ k) * (a * d) := by ac_rfl
        have heq2 : b ^ k * b * (c ^ k * c) = (b ^ k * c ^ k) * (b * c) := by ac_rfl
        rw [heq1, heq2]
        exact mul_lt_mul_strict ih' h

private theorem tv_bound_weierstrass_ratio (d r : Nat) (hd : 1 ≤ d) (hle : d ≤ r) :
    let Gr := grReps d (d + r)
    let Wtot := 2 ^ (3 * triCount (d + r))
    tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length * 2 ^ r ≤
      2 * Wtot * Gr.length * (2 ^ d - 1) := by
  have h := grassmann_u2lu1_tv_bound d r hd hle
  have h1 := Nat.mul_le_mul_right (2 ^ r) h.1
  have h2 := Nat.mul_le_mul_left (2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length) h.2.1
  have htrans := Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h2)
  have hdiv : tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1)
        (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length * 2 ^ r * 2 ^ (d * r) ≤
      2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length * (2 ^ d - 1) * 2 ^ (d * r) := by
    calc _ = tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1)
              (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length * 2 ^ (d * r) * 2 ^ r := by ac_rfl
      _ ≤ 2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length * (2 ^ d - 1) * 2 ^ (d * r) := by
          exact Nat.le_trans htrans (Nat.le_of_eq (by ac_rfl))
  exact Nat.le_of_mul_le_mul_right hdiv (Nat.two_pow_pos (d * r))

private theorem tv_frac_lt_dyadic (d r k e num_c den_c num exp : Nat)
    (hd : 1 ≤ d) (hle : d ≤ r) (hkr : k + e = r)
    (hnum_c : num_c = 2 ^ d - 1) (hden_c : den_c = 2 ^ e)
    (hcert : num_c ^ exp * 2 ^ num < den_c ^ exp) :
    let Gr := grReps d (d + r)
    let Wtot := 2 ^ (3 * triCount (d + r))
    tvSum Gr (u2lu1SubspaceCount d r) (fun _ => 1) Wtot Gr.length ^ exp * 2 ^ (exp * k + num) <
      (2 * Wtot * Gr.length) ^ exp := by
  dsimp only
  subst hnum_c; subst hden_c
  have hbase := tv_bound_weierstrass_ratio d r hd hle
  have hpow := Nat.pow_le_pow_left hbase exp
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h2r : (2 ^ r) ^ exp = (2 ^ e) ^ exp * 2 ^ (exp * k) := by
    rw [← hkr, Nat.add_comm k e, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k exp]
  rw [h2r] at hpow
  have hmul := Nat.mul_le_mul_right (2 ^ num) hpow
  have hDpos : 0 < 2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length := by
    have hne : 0 < (grReps d (d + r)).length := by
      have hrel := grReps_card_rel d (d + r)
      have hpos := fullRankCount_pos d (d + r) (Nat.le_add_right d r)
      rw [← length_allFullRank, hrel] at hpos
      exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hpos; omega)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) hne
  have hDpow : 0 < (2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length) ^ exp :=
    Nat.pow_pos hDpos
  have hlt := Nat.mul_lt_mul_of_pos_left hcert hDpow
  have hLHS : tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1)
        (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length ^ exp *
        2 ^ (exp * k + num) * (2 ^ e) ^ exp =
      tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1)
        (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length ^ exp *
        ((2 ^ e) ^ exp * 2 ^ (exp * k)) * 2 ^ num := by
    rw [Nat.pow_add]; ac_rfl
  have hcomb : tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1)
        (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length ^ exp *
        2 ^ (exp * k + num) * (2 ^ e) ^ exp <
      (2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length) ^ exp * (2 ^ e) ^ exp := by
    calc _ = tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1)
              (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length ^ exp *
              ((2 ^ e) ^ exp * 2 ^ (exp * k)) * 2 ^ num := hLHS
      _ ≤ (2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length) ^ exp *
              (2 ^ d - 1) ^ exp * 2 ^ num := hmul
      _ = (2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length) ^ exp *
              ((2 ^ d - 1) ^ exp * 2 ^ num) := by ac_rfl
      _ < (2 * 2 ^ (3 * triCount (d + r)) * (grReps d (d + r)).length) ^ exp * (2 ^ e) ^ exp := hlt
  exact Nat.lt_of_mul_lt_mul_right hcomb

private theorem bonferroni_step_nat (D S X : Nat) :
    ((D + X) ^ 2 + S ^ 2) * D + (S + X) * (D + X) ^ 2 ≤
    ((D + X) ^ 2 + (S + X) ^ 2) * (D + X) + S * (D + X) * D := by
  let R := D + X
  have sq_add : ∀ a b : Nat, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := fun a b => by
    rw [Nat.pow_two, Nat.pow_two, Nat.pow_two]
    calc (a + b) * (a + b) = a * (a + b) + b * (a + b) := Nat.add_mul a b (a + b)
      _ = (a * a + a * b) + (b * a + b * b) := by rw [Nat.mul_add, Nat.mul_add]
      _ = a * a + (a * b + a * b) + b * b := by ac_rfl
      _ = a * a + 2 * a * b + b * b := by rw [← Nat.two_mul (a * b), Nat.mul_assoc]
  have hL1 : (R ^ 2 + S ^ 2) * D + (S + X) * R ^ 2 =
      R ^ 3 + (S * R ^ 2 + S ^ 2 * D) := by
    calc (R ^ 2 + S ^ 2) * D + (S + X) * R ^ 2
      _ = R ^ 2 * D + R ^ 2 * X + (S * R ^ 2 + S ^ 2 * D) := by
          rw [Nat.add_mul, Nat.add_mul]; ac_rfl
      _ = R ^ 2 * R + (S * R ^ 2 + S ^ 2 * D) := by
          rw [← Nat.mul_add]
      _ = R ^ 3 + (S * R ^ 2 + S ^ 2 * D) := by
          rw [show R ^ 3 = R ^ 2 * R from Nat.pow_succ R 2]
  have hL2 : S * (D + X) ^ 2 = S * D ^ 2 + 2 * S * D * X + S * X ^ 2 := by
    rw [sq_add D X, Nat.mul_add, Nat.mul_add]; ac_rfl
  have hR1 : (R ^ 2 + (S + X) ^ 2) * R + S * R * D =
      R ^ 3 + ((S + X) ^ 2 * R + S * R * D) := by
    rw [Nat.add_mul, show R ^ 3 = R ^ 2 * R from Nat.pow_succ R 2, Nat.add_assoc]
  have hR2 : (S + X) ^ 2 * (D + X) + S * (D + X) * D =
      (S * D ^ 2 + 2 * S * D * X + S * X ^ 2 + S ^ 2 * D) +
      (S ^ 2 * X + S * X ^ 2 + X ^ 2 * D + X ^ 3 + S * X * D) := by
    have hSRD : S * (D + X) * D = S * D ^ 2 + S * X * D := by
      rw [Nat.mul_add, Nat.add_mul, Nat.pow_two]; ac_rfl
    rw [sq_add S X, hSRD, Nat.mul_add]
    have hD1 : (S ^ 2 + 2 * S * X + X ^ 2) * D = S ^ 2 * D + 2 * S * D * X + X ^ 2 * D := by
      rw [Nat.add_mul, Nat.add_mul]; ac_rfl
    have hX1 : (S ^ 2 + 2 * S * X + X ^ 2) * X = S ^ 2 * X + 2 * S * X ^ 2 + X ^ 3 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (2 * S) X X, ← Nat.pow_two X, ← Nat.pow_succ X 2]
    rw [hD1, hX1]
    have htwo : 2 * S * X ^ 2 = S * X ^ 2 + S * X ^ 2 := by
      rw [Nat.mul_assoc, Nat.two_mul]
    rw [htwo]
    ac_rfl
  dsimp only [R] at hL1 hR1 ⊢
  rw [hL1, hL2, hR1, hR2]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

private theorem bonferroni_prod_bound_pos : ∀ (d r : Nat), d ≤ r →
    fullRankCount d r * 2 ^ (2 * r) + (2 ^ d - 1) * 2 ^ r * 2 ^ (d * r) ≤
    (2 ^ (2 * r) + (2 ^ d - 1) ^ 2) * 2 ^ (d * r)
  | 0, r, _ => by simp [fullRankCount]
  | d + 1, r, hdr => by
      have hdr0 : d ≤ r := Nat.le_trans (Nat.le_succ d) hdr
      have ih := bonferroni_prod_bound_pos d r hdr0
      let P := fullRankCount d r
      let S := 2 ^ d - 1
      let X := 2 ^ d
      let R := 2 ^ r
      let Q := 2 ^ (d * r)
      have hXR : X ≤ R := Nat.pow_le_pow_right (by decide) hdr0
      let D := R - X
      have hRD : R = D + X := (Nat.sub_add_cancel hXR).symm
      have hSX : 2 ^ (d + 1) - 1 = S + X := by
        have hX1 : 1 ≤ X := Nat.two_pow_pos d
        have hp : 2 ^ (d + 1) = X + X := by rw [Nat.pow_succ, Nat.mul_two]
        dsimp only [S, X] at *; omega
      have hRR : 2 ^ (2 * r) = R ^ 2 := by
        rw [Nat.two_mul, Nat.pow_add, Nat.pow_two]
      have hQR : 2 ^ ((d + 1) * r) = Q * R := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
      have hP1 : fullRankCount (d + 1) r = P * D := rfl
      rw [hP1, hSX, hRR, hQR]
      rw [hRR] at ih
      have hmulD := Nat.mul_le_mul_right D ih
      have hadd := Nat.add_le_add_right hmulD ((S + X) * R ^ 2 * Q)
      have hstep := Nat.mul_le_mul_right Q (bonferroni_step_nat D S X)
      rw [← hRD] at hstep
      have hLHS1 : (P * R ^ 2 + S * R * Q) * D + (S + X) * R ^ 2 * Q =
          P * D * R ^ 2 + (S + X) * R * (Q * R) + S * R * D * Q := by
        rw [Nat.add_mul, Nat.pow_two R]; ac_rfl
      have hRHS1 : (R ^ 2 + S ^ 2) * Q * D + (S + X) * R ^ 2 * Q =
          ((R ^ 2 + S ^ 2) * D + (S + X) * R ^ 2) * Q := by
        rw [Nat.add_mul ((R ^ 2 + S ^ 2) * D) ((S + X) * R ^ 2) Q]; ac_rfl
      have hRHS2 : ((R ^ 2 + (S + X) ^ 2) * R + S * R * D) * Q =
          (R ^ 2 + (S + X) ^ 2) * (Q * R) + S * R * D * Q := by
        rw [Nat.add_mul ((R ^ 2 + (S + X) ^ 2) * R) (S * R * D) Q]; ac_rfl
      have hcomb := Nat.le_trans hadd (Nat.le_of_eq hRHS1)
      have hcomb2 := Nat.le_trans hcomb (Nat.le_trans hstep (Nat.le_of_eq hRHS2))
      rw [hLHS1] at hcomb2
      exact Nat.le_of_add_le_add_right hcomb2

private theorem bonferroni_tv_reverse_cert (d r s_shift r_lb c_lb num k exp : Nat)
    (hd : 1 ≤ d) (hdr : d ≤ r) (hsr : s_shift ≤ r) (_hkr : k ≤ r + s_shift)
    (_hquad : (2 ^ d - 1) ^ 2 ≤ 2 ^ (r - s_shift))
    (hr_def : r_lb = 2 ^ (r + s_shift - k))
    (hc_def : c_lb = (2 ^ d - 1) * 2 ^ s_shift - 1)
    (hcert : r_lb ^ exp < c_lb ^ exp * 2 ^ num) :
    (2 ^ (d * r)) ^ exp <
      (2 ^ (d * r) - fullRankCount d r) ^ exp * 2 ^ (exp * k + num) := by
  subst hr_def
  have hbonf := bonferroni_prod_bound_pos d r hdr
  have hP_le : fullRankCount d r ≤ 2 ^ (d * r) := fullRankCount_le_pow d r
  have h1d : 1 ≤ 2 ^ d - 1 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  have hc1 : 1 ≤ (2 ^ d - 1) * 2 ^ s_shift := Nat.mul_pos h1d (Nat.two_pow_pos s_shift)
  have hsplit : c_lb * 2 ^ (r - s_shift) + (2 ^ d - 1) ^ 2 ≤ (2 ^ d - 1) * 2 ^ r := by
    have hpow : 2 ^ s_shift * 2 ^ (r - s_shift) = 2 ^ r := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hsr]
    have hc_mul : c_lb * 2 ^ (r - s_shift) + 2 ^ (r - s_shift) = (2 ^ d - 1) * 2 ^ r := by
      rw [hc_def, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, hpow]
      have hle : 2 ^ (r - s_shift) ≤ (2 ^ d - 1) * 2 ^ r := by
        rw [← hpow, ← Nat.mul_assoc]
        calc 2 ^ (r - s_shift)
          _ = 1 * 2 ^ (r - s_shift) := (Nat.one_mul _).symm
          _ ≤ (2 ^ d - 1) * 2 ^ s_shift * 2 ^ (r - s_shift) :=
              Nat.mul_le_mul_right (2 ^ (r - s_shift)) hc1
      exact Nat.sub_add_cancel hle
    omega
  have hdiff : c_lb * 2 ^ (r - s_shift) * 2 ^ (d * r) ≤
      (2 ^ (d * r) - fullRankCount d r) * 2 ^ (2 * r) := by
    have hmul_q := Nat.mul_le_mul_right (2 ^ (d * r)) hsplit
    rw [Nat.add_mul] at hmul_q
    have hcomb := Nat.le_trans (Nat.add_le_add_left hmul_q (fullRankCount d r * 2 ^ (2 * r))) hbonf
    rw [Nat.add_mul] at hcomb
    have hsub_add : (2 ^ (d * r) - fullRankCount d r) * 2 ^ (2 * r) + fullRankCount d r * 2 ^ (2 * r) =
        2 ^ (2 * r) * 2 ^ (d * r) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hP_le, Nat.mul_comm]
    rw [← hsub_add] at hcomb
    have hre1 : fullRankCount d r * 2 ^ (2 * r) +
        (c_lb * 2 ^ (r - s_shift) * 2 ^ (d * r) + (2 ^ d - 1) ^ 2 * 2 ^ (d * r)) =
        c_lb * 2 ^ (r - s_shift) * 2 ^ (d * r) +
        (fullRankCount d r * 2 ^ (2 * r) + (2 ^ d - 1) ^ 2 * 2 ^ (d * r)) := by ac_rfl
    have hre2 : (2 ^ (d * r) - fullRankCount d r) * 2 ^ (2 * r) + fullRankCount d r * 2 ^ (2 * r) +
        (2 ^ d - 1) ^ 2 * 2 ^ (d * r) =
        (2 ^ (d * r) - fullRankCount d r) * 2 ^ (2 * r) +
        (fullRankCount d r * 2 ^ (2 * r) + (2 ^ d - 1) ^ 2 * 2 ^ (d * r)) := by ac_rfl
    rw [hre1, hre2] at hcomb
    exact Nat.le_of_add_le_add_right hcomb
  have hpow_d := Nat.pow_le_pow_left hdiff exp
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpow_d
  have h2r_exp : (2 ^ (2 * r)) ^ exp =
      (2 ^ (r - s_shift)) ^ exp * (2 ^ (r + s_shift - k)) ^ exp * 2 ^ (exp * k) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have hrk : (r - s_shift) + (r + s_shift - k) + k = 2 * r := by omega
    rw [Nat.mul_comm exp k, ← Nat.add_mul, ← Nat.add_mul, hrk, Nat.mul_comm]
  rw [h2r_exp] at hpow_d
  let R1 := (2 ^ (r - s_shift)) ^ exp
  let R2 := (2 ^ (r + s_shift - k)) ^ exp
  let K := 2 ^ (exp * k)
  let Q := (2 ^ (d * r)) ^ exp
  let D := (2 ^ (d * r) - fullRankCount d r) ^ exp
  have hposR1QK : 0 < R1 * Q * K :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos (r - s_shift))) (Nat.pow_pos (Nat.two_pow_pos (d * r))))
      (Nat.two_pow_pos (exp * k))
  have hlt1 : (R1 * Q * K) * R2 < (R1 * Q * K) * (c_lb ^ exp * 2 ^ num) :=
    Nat.mul_lt_mul_of_pos_left hcert hposR1QK
  have hle2 : c_lb ^ exp * R1 * Q * K * 2 ^ num ≤ D * (R1 * R2 * K) * K * 2 ^ num :=
    Nat.mul_le_mul_right (2 ^ num) (Nat.mul_le_mul_right K hpow_d)
  have hcomb_lt : Q * (R1 * R2 * K) < (D * 2 ^ (exp * k + num)) * (R1 * R2 * K) := by
    calc Q * (R1 * R2 * K)
      _ = (R1 * Q * K) * R2 := by ac_rfl
      _ < (R1 * Q * K) * (c_lb ^ exp * 2 ^ num) := hlt1
      _ = c_lb ^ exp * R1 * Q * K * 2 ^ num := by ac_rfl
      _ ≤ D * (R1 * R2 * K) * K * 2 ^ num := hle2
      _ = (D * (K * 2 ^ num)) * (R1 * R2 * K) := by ac_rfl
      _ = (D * 2 ^ (exp * k + num)) * (R1 * R2 * K) := by
          rw [show K * 2 ^ num = 2 ^ (exp * k + num) from (Nat.pow_add 2 (exp * k) num).symm]
  exact Nat.lt_of_mul_lt_mul_right hcomb_lt

private theorem forward_scaled_pow (A B p q num k : Nat) (hk : 1 ≤ k)
    (h1 : A * q < B * p) (h2 : p ^ k * 2 ^ num < q ^ k) :
    A ^ k * 2 ^ num < B ^ k := by
  have hp := pow_lt_pow_of_scaled A B p q k hk h1
  have hlt := mul_lt_mul_strict hp h2
  have hcomb : (A ^ k * 2 ^ num) * (p ^ k * q ^ k) < B ^ k * (p ^ k * q ^ k) := by
    calc (A ^ k * 2 ^ num) * (p ^ k * q ^ k)
      _ = (A ^ k * q ^ k) * (p ^ k * 2 ^ num) := by ac_rfl
      _ < (B ^ k * p ^ k) * q ^ k := hlt
      _ = B ^ k * (p ^ k * q ^ k) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hcomb

private theorem tvSum_congr_f {α : Type} (L : List α) (f g den : α → Nat) (W D : Nat)
    (h : ∀ x, f x = g x) :
    tvSum L f den W D = tvSum L g den W D := by
  have heq : f = g := funext h
  rw [heq]

private theorem tv_bound_weierstrass_ratio_m (d r m : Nat) (hm : m = d + r)
    (hd : 1 ≤ d) (hle : d ≤ r)
    (cnt : Mat d m → Nat)
    (hcnt : ∀ R : Mat d m, cnt R = u2lu1SubspaceCount d r (hm ▸ R)) :
    let Gr := grReps d m
    let Wtot := 2 ^ (3 * triCount m)
    tvSum Gr cnt (fun _ => 1) Wtot Gr.length * 2 ^ r ≤
      2 * Wtot * Gr.length * (2 ^ d - 1) := by
  subst hm
  have h1 : tvSum (grReps d (d + r)) cnt (fun _ => 1) (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length =
      tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1) (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length :=
    tvSum_congr_f _ _ _ _ _ _ hcnt
  dsimp only
  rw [h1]
  exact tv_bound_weierstrass_ratio d r hd hle

private theorem tv_frac_lt_dyadic_m (d r m : Nat) (hm : m = d + r)
    (k e num_c den_c num exp : Nat)
    (hd : 1 ≤ d) (hle : d ≤ r) (hkr : k + e = r)
    (hnum_c : num_c = 2 ^ d - 1) (hden_c : den_c = 2 ^ e)
    (hcert : num_c ^ exp * 2 ^ num < den_c ^ exp)
    (cnt : Mat d m → Nat)
    (hcnt : ∀ R : Mat d m, cnt R = u2lu1SubspaceCount d r (hm ▸ R)) :
    let Gr := grReps d m
    let Wtot := 2 ^ (3 * triCount m)
    tvSum Gr cnt (fun _ => 1) Wtot Gr.length ^ exp * 2 ^ (exp * k + num) <
      (2 * Wtot * Gr.length) ^ exp := by
  subst hm
  have h1 : tvSum (grReps d (d + r)) cnt (fun _ => 1) (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length =
      tvSum (grReps d (d + r)) (u2lu1SubspaceCount d r) (fun _ => 1) (2 ^ (3 * triCount (d + r))) (grReps d (d + r)).length :=
    tvSum_congr_f _ _ _ _ _ _ hcnt
  dsimp only
  rw [h1]
  exact tv_frac_lt_dyadic d r k e num_c den_c num exp hd hle hkr hnum_c hden_c hcert

/-- **F_A (`m = 173, d = 9, r = 164`):** Exact `U_2 L U_1` Grassmannian TV distance satisfies
`Δ(D_9, U_9) < 2^{-155}` AND `< 2^{-155.0028} = 2^{-(155 + 7/2500)}`.
(Exact analytic `511 / 2^164 ≈ 2^{-155.002820519}`.) -/
theorem grassmann_m173_d9_tv_bound :
    let Gr := grReps 9 173
    let Wtot := 2 ^ (3 * triCount 173)
    tvSum Gr (u2lu1SubspaceCount 9 164) (fun _ => 1) Wtot Gr.length * 2 ^ 155 <
      2 * Wtot * Gr.length ∧
    tvSum Gr (u2lu1SubspaceCount 9 164) (fun _ => 1) Wtot Gr.length ^ 2500 *
        2 ^ (2500 * 155 + 7) <
      (2 * Wtot * Gr.length) ^ 2500 := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.pow_one, Nat.one_mul, Nat.add_zero] using
      tv_frac_lt_dyadic_m 9 164 173 rfl 155 9 511 512 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (u2lu1SubspaceCount 9 164) (fun _ => rfl)
  · have h100 : 511 ^ 100 * 1000 < 512 ^ 100 * 823 := by decide
    have h25 : 823 ^ 25 * 2 ^ 7 < 1000 ^ 25 := by decide
    have h2500 := forward_scaled_pow (511 ^ 100) (512 ^ 100) 823 1000 7 25 (by decide) h100 h25
    rw [← Nat.pow_mul, ← Nat.pow_mul, show (100 * 25 : Nat) = 2500 from rfl] at h2500
    exact tv_frac_lt_dyadic_m 9 164 173 rfl 155 9 511 512 7 2500
      (by decide) (by decide) (by decide) (by decide) (by decide) h2500
      (u2lu1SubspaceCount 9 164) (fun _ => rfl)

/-- **F_B (`m = 173, d = 8, r = 165`):** Exact `U_2 L U_1` Grassmannian TV distance satisfies
`Δ(D_8, U_8) < 2^{-157}` AND `< 2^{-157.0056} = 2^{-(157 + 7/1250)}`.
(Exact analytic `255 / 2^165 ≈ 2^{-157.005646563}`.) -/
theorem grassmann_m173_d8_tv_bound :
    let Gr := grReps 8 173
    let Wtot := 2 ^ (3 * triCount 173)
    tvSum Gr (u2lu1SubspaceCount 8 165) (fun _ => 1) Wtot Gr.length * 2 ^ 157 <
      2 * Wtot * Gr.length ∧
    tvSum Gr (u2lu1SubspaceCount 8 165) (fun _ => 1) Wtot Gr.length ^ 1250 *
        2 ^ (1250 * 157 + 7) <
      (2 * Wtot * Gr.length) ^ 1250 := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.pow_one, Nat.one_mul, Nat.add_zero] using
      tv_frac_lt_dyadic_m 8 165 173 rfl 157 8 255 256 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (u2lu1SubspaceCount 8 165) (fun _ => rfl)
  · have h50 : 255 ^ 50 * 1000 < 256 ^ 50 * 823 := by decide
    have h25 : 823 ^ 25 * 2 ^ 7 < 1000 ^ 25 := by decide
    have h1250 := forward_scaled_pow (255 ^ 50) (256 ^ 50) 823 1000 7 25 (by decide) h50 h25
    rw [← Nat.pow_mul, ← Nat.pow_mul, show (50 * 25 : Nat) = 1250 from rfl] at h1250
    exact tv_frac_lt_dyadic_m 8 165 173 rfl 157 8 255 256 7 1250
      (by decide) (by decide) (by decide) (by decide) (by decide) h1250
      (u2lu1SubspaceCount 8 165) (fun _ => rfl)

/-- **F_2 (`m = 173, d = 11, r = 162`):** Exact `U_2 L U_1` Grassmannian TV distance satisfies
`Δ(D_11, U_11) < 2^{-151}` AND `< 2^{-151.0007} = 2^{-(151 + 7/10000)}`.
(Exact analytic `2047 / 2^162 ≈ 2^{-151.000704613}`.) -/
theorem grassmann_m173_d11_tv_bound :
    let Gr := grReps 11 173
    let Wtot := 2 ^ (3 * triCount 173)
    tvSum Gr (u2lu1SubspaceCount 11 162) (fun _ => 1) Wtot Gr.length * 2 ^ 151 <
      2 * Wtot * Gr.length ∧
    tvSum Gr (u2lu1SubspaceCount 11 162) (fun _ => 1) Wtot Gr.length ^ 10000 *
        2 ^ (10000 * 151 + 7) <
      (2 * Wtot * Gr.length) ^ 10000 := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.pow_one, Nat.one_mul, Nat.add_zero] using
      tv_frac_lt_dyadic_m 11 162 173 rfl 151 11 2047 2048 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (u2lu1SubspaceCount 11 162) (fun _ => rfl)
  · have h200 : 2047 ^ 200 * 1000 < 2048 ^ 200 * 907 := by decide
    have h50 : 907 ^ 50 * 2 ^ 7 < 1000 ^ 50 := by decide
    have h10000 := forward_scaled_pow (2047 ^ 200) (2048 ^ 200) 907 1000 7 50 (by decide) h200 h50
    rw [← Nat.pow_mul, ← Nat.pow_mul, show (200 * 50 : Nat) = 10000 from rfl] at h10000
    exact tv_frac_lt_dyadic_m 11 162 173 rfl 151 11 2047 2048 7 10000
      (by decide) (by decide) (by decide) (by decide) (by decide) h10000
      (u2lu1SubspaceCount 11 162) (fun _ => rfl)

private theorem joint_tv_scaled_nat (tA DA tB DB t2 D2 exp k150 k223 : Nat)
    (hDpos : 0 < DA * DB * D2)
    (h165 : (2 : Nat) ^ 165 = 2 ^ 15 * 2 ^ k150)
    (hA : tA * 2 ^ 164 ≤ DA * (2 ^ 9 - 1))
    (hB : tB * 2 ^ 165 ≤ DB * (2 ^ 8 - 1))
    (h2 : t2 * 2 ^ 162 ≤ D2 * (2 ^ 11 - 1))
    (hcert : 17653 ^ exp * 2 ^ k223 < (2 ^ 15) ^ exp) :
    (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) * 2 ^ 165 ≤ DA * DB * D2 * 17653 ∧
    (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) ^ exp * 2 ^ (exp * k150 + k223) <
      (DA * DB * D2) ^ exp := by
  have hA' : tA * 2 ^ 165 ≤ DA * 1022 := by
    have hmul := Nat.mul_le_mul_right 2 hA
    calc tA * 2 ^ 165 = tA * 2 ^ 164 * 2 := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ DA * (2 ^ 9 - 1) * 2 := hmul
      _ = DA * 1022 := by rw [Nat.mul_assoc]
  have hB' : tB * 2 ^ 165 ≤ DB * 255 := by
    calc tB * 2 ^ 165 ≤ DB * (2 ^ 8 - 1) := hB
      _ = DB * 255 := rfl
  have h2' : t2 * 2 ^ 165 ≤ D2 * 16376 := by
    have hmul := Nat.mul_le_mul_right 8 h2
    calc t2 * 2 ^ 165 = t2 * 2 ^ 162 * 8 := by
          rw [show (165 : Nat) = 162 + 3 from rfl, Nat.pow_add, show 2 ^ 3 = 8 from rfl]; ac_rfl
      _ ≤ D2 * (2 ^ 11 - 1) * 8 := hmul
      _ = D2 * 16376 := by rw [Nat.mul_assoc]
  have hjoint : (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) * 2 ^ 165 ≤ DA * DB * D2 * 17653 := by
    have p1 : tA * DB * D2 * 2 ^ 165 ≤ DA * DB * D2 * 1022 := by
      have := Nat.mul_le_mul_right (DB * D2) hA'
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))
    have p2 : DA * tB * D2 * 2 ^ 165 ≤ DA * DB * D2 * 255 := by
      have := Nat.mul_le_mul_right (DA * D2) hB'
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))
    have p3 : DA * DB * t2 * 2 ^ 165 ≤ DA * DB * D2 * 16376 := by
      have := Nat.mul_le_mul_right (DA * DB) h2'
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))
    have hsum := Nat.add_le_add (Nat.add_le_add p1 p2) p3
    have hL : (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) * 2 ^ 165 =
        tA * DB * D2 * 2 ^ 165 + DA * tB * D2 * 2 ^ 165 + DA * DB * t2 * 2 ^ 165 := by
      rw [Nat.add_mul, Nat.add_mul]
    have hR : DA * DB * D2 * 1022 + DA * DB * D2 * 255 + DA * DB * D2 * 16376 =
        DA * DB * D2 * 17653 := by
      rw [← Nat.mul_add, ← Nat.mul_add]
    rw [← hL, hR] at hsum
    exact hsum
  refine ⟨hjoint, ?_⟩
  have hpow := Nat.pow_le_pow_left hjoint exp
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h2_165 : (2 ^ 165 : Nat) ^ exp = (2 ^ 15) ^ exp * 2 ^ (exp * k150) := by
    calc (2 ^ 165 : Nat) ^ exp = (2 ^ 15 * 2 ^ k150) ^ exp := by rw [h165]
      _ = (2 ^ 15) ^ exp * (2 ^ k150) ^ exp := Nat.mul_pow _ _ _
      _ = (2 ^ 15) ^ exp * 2 ^ (exp * k150) := by
          congr 1; rw [← Nat.pow_mul, Nat.mul_comm k150 exp]
  rw [h2_165] at hpow
  have hmul := Nat.mul_le_mul_right (2 ^ k223) hpow
  have hDpow : 0 < (DA * DB * D2) ^ exp := Nat.pow_pos hDpos
  have hlt := Nat.mul_lt_mul_of_pos_left hcert hDpow
  have hreassoc : ∀ a b c d : Nat, a * (b * c) * d = a * (d * b) * c := fun a b c d => by ac_rfl
  have hcomb : (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) ^ exp * 2 ^ (exp * k150 + k223) * (2 ^ 15) ^ exp <
      (DA * DB * D2) ^ exp * (2 ^ 15) ^ exp := by
    calc _ = (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) ^ exp *
              (2 ^ (exp * k150) * 2 ^ k223) * (2 ^ 15) ^ exp := by rw [Nat.pow_add]
      _ = (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) ^ exp *
              ((2 ^ 15) ^ exp * 2 ^ (exp * k150)) * 2 ^ k223 := hreassoc _ _ _ _
      _ ≤ (DA * DB * D2) ^ exp * 17653 ^ exp * 2 ^ k223 := hmul
      _ = (DA * DB * D2) ^ exp * (17653 ^ exp * 2 ^ k223) := Nat.mul_assoc _ _ _
      _ < (DA * DB * D2) ^ exp * (2 ^ 15) ^ exp := hlt
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- **Joint Union Bound (`m = 173, d_A = 9, d_B = 8, d_2 = 11`):**
`Δ_A + Δ_B + Δ_2 ≤ 511/2^164 + 255/2^165 + 2047/2^162 = 17653 / 2^165 < 2^{-150.892} = 2^{-(150 + 223/250)}`.
(Exact `log2(17653 / 2^165) ≈ -150.892374241`.) -/
theorem grassmann_m173_joint_tv_bound :
    let Wtot := 2 ^ (3 * triCount 173)
    let tA := tvSum (grReps 9 173) (u2lu1SubspaceCount 9 164) (fun _ => 1) Wtot (grReps 9 173).length
    let DA := 2 * Wtot * (grReps 9 173).length
    let tB := tvSum (grReps 8 173) (u2lu1SubspaceCount 8 165) (fun _ => 1) Wtot (grReps 8 173).length
    let DB := 2 * Wtot * (grReps 8 173).length
    let t2 := tvSum (grReps 11 173) (u2lu1SubspaceCount 11 162) (fun _ => 1) Wtot (grReps 11 173).length
    let D2 := 2 * Wtot * (grReps 11 173).length
    (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) * 2 ^ 165 ≤ DA * DB * D2 * 17653 ∧
    (tA * DB * D2 + DA * tB * D2 + DA * DB * t2) ^ 250 * 2 ^ (250 * 150 + 223) <
      (DA * DB * D2) ^ 250 := by
  have hDpos :
      0 < (2 * 2 ^ (3 * triCount 173) * (grReps 9 173).length) *
          (2 * 2 ^ (3 * triCount 173) * (grReps 8 173).length) *
          (2 * 2 ^ (3 * triCount 173) * (grReps 11 173).length) := by
    have gpos : ∀ d, d ≤ 173 → 0 < (grReps d 173).length := fun d hd => by
      have hrel := grReps_card_rel d 173
      have hpos := fullRankCount_pos d 173 hd
      rw [← length_allFullRank, hrel] at hpos
      exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hpos; omega)
    exact Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (gpos 9 (by decide)))
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (gpos 8 (by decide))))
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (gpos 11 (by decide)))
  exact joint_tv_scaled_nat _ _ _ _ _ _ 250 150 223 hDpos
    (by rw [show (165 : Nat) = 15 + 150 from rfl, Nat.pow_add])
    (tv_bound_weierstrass_ratio_m 9 164 173 rfl (by decide) (by decide) (u2lu1SubspaceCount 9 164) (fun _ => rfl))
    (tv_bound_weierstrass_ratio_m 8 165 173 rfl (by decide) (by decide) (u2lu1SubspaceCount 8 165) (fun _ => rfl))
    (tv_bound_weierstrass_ratio_m 11 162 173 rfl (by decide) (by decide) (u2lu1SubspaceCount 11 162) (fun _ => rfl))
    (by decide)

private theorem reverse_scaled_pow (A B p q z k : Nat) (hk : 1 ≤ k)
    (h1 : A * q < B * p) (h2 : p ^ k < q ^ k * z) :
    A ^ k < B ^ k * z := by
  have hp := pow_lt_pow_of_scaled A B p q k hk h1
  have hle : B ^ k * p ^ k ≤ B ^ k * (q ^ k * z) := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
  have hlt := Nat.lt_of_lt_of_le hp hle
  have hcomb : A ^ k * q ^ k < (B ^ k * z) * q ^ k := by
    calc A ^ k * q ^ k < B ^ k * (q ^ k * z) := hlt
      _ = (B ^ k * z) * q ^ k := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- **Three-Decimal Prose-Rounding Boundary Certificates (`m = 173`):**
Proves transparently that the exact analytic Weierstrass formula `1 - ∏_{i=0}^{d-1}(1 - 2^{i-(m-d)})`
(and hence `(2^{d*r} - fullRankCount d r) / 2^{d*r}`) strictly EXCEEDS the aggressive 3-decimal prose
roundings `2^{-155.003}`, `2^{-157.006}`, and `2^{-151.001}` from `slice_3_kem_sub30kb_rank.md`,
explaining why the tight verified exponents in `grassmann_m173_d*_tv_bound` are `-155.0028`, `-157.0056`, `-151.0007`. -/
theorem grassmann_m173_prose_3dec_reverse_bounds :
    (2 ^ (9 * 164)) ^ 1000 < (2 ^ (9 * 164) - fullRankCount 9 164) ^ 1000 * 2 ^ (1000 * 155 + 3) ∧
    (2 ^ (8 * 165)) ^ 500 < (2 ^ (8 * 165) - fullRankCount 8 165) ^ 500 * 2 ^ (500 * 157 + 3) ∧
    (2 ^ (11 * 162)) ^ 1000 < (2 ^ (11 * 162) - fullRankCount 11 162) ^ 1000 * 2 ^ (1000 * 151 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h200 : (524288 : Nat) ^ 200 * 67 < 523263 ^ 200 * 100 := by decide
    have h5 : (100 : Nat) ^ 5 < 67 ^ 5 * 2 ^ 3 := by decide
    have hr := reverse_scaled_pow (524288 ^ 200) (523263 ^ 200) 100 67 (2 ^ 3) 5 (by decide) h200 h5
    rw [← Nat.pow_mul, ← Nat.pow_mul, show (200 * 5 : Nat) = 1000 from rfl] at hr
    exact bonferroni_tv_reverse_cert 9 164 10 524288 523263 3 155 1000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr
  · have h125 : (262144 : Nat) ^ 125 * 3 < 261119 ^ 125 * 5 := by decide
    have h4 : (5 : Nat) ^ 4 < 3 ^ 4 * 2 ^ 3 := by decide
    have hr := reverse_scaled_pow (262144 ^ 125) (261119 ^ 125) 5 3 (2 ^ 3) 4 (by decide) h125 h4
    rw [← Nat.pow_mul, ← Nat.pow_mul, show (125 * 4 : Nat) = 500 from rfl] at hr
    exact bonferroni_tv_reverse_cert 8 165 10 262144 261119 3 157 500
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr
  · have h200 : (2097152 : Nat) ^ 200 * 90 < 2096127 ^ 200 * 100 := by decide
    have h5 : (100 : Nat) ^ 5 < 90 ^ 5 * 2 ^ 1 := by decide
    have hr := reverse_scaled_pow (2097152 ^ 200) (2096127 ^ 200) 100 90 (2 ^ 1) 5 (by decide) h200 h5
    rw [← Nat.pow_mul, ← Nat.pow_mul, show (200 * 5 : Nat) = 1000 from rfl] at hr
    exact bonferroni_tv_reverse_cert 11 162 10 2097152 2096127 1 151 1000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr

end InkPoolProofs.GrassmannU2LU1


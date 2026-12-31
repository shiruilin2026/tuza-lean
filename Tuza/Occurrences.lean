import Tuza.DirectGradient
import Mathlib.Tactic.FieldSimp

/-!
# Deleting frequently occurring signs (Corollary 23.5)

Expand a sum of local functions on the Boolean cube into Walsh characters.
A local function supported on at most `D` coordinates contributes at most
`2^D` distinct supports. Double-counting occurrences bounds the set of
frequent coordinates. Resampling only those coordinates retains just the
characters avoiding them, and preserves the constant term.
-/

namespace Tuza.Spread

open Tuza.Signs Tuza.Gradient Finset
open scoped BigOperators
noncomputable section

variable {m D : ℕ} {B R : ℝ} {f : Cube m → ℝ} {I S X : Support m}
  {F : Finset (Support m)}

/-- At most `B` summands, each depending on at most `D` signs.
In this part of the argument the summands may be real valued. -/
def LocalTerms (D : ℕ) (B : ℝ) (f : Cube m → ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Support m) (g : Fin n → Cube m → ℝ),
    (n : ℝ) ≤ B ∧ (∀ i, (s i).card ≤ D) ∧
    (∀ i x y, (∀ j ∈ s i, x j = y j) → g i x = g i y) ∧
    ∀ x, f x = ∑ i, g i x

def coeff (f : Cube m → ℝ) (I : Support m) : ℝ :=
  𝔼 x, f x * chi I x

lemma character_kernel (x y : Cube m) :
    (∑ I : Support m, chi I x * chi I y) =
      if x = y then (Fintype.card (Cube m) : ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [chi_sq, Cube, Support]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    let z (j : Fin m) : ℝ := (if x j then 1 else -1) * (if y j then 1 else -1)
    have hz : 1 + z i = 0 := by
      unfold z
      cases hx : x i <;> cases hy : y i <;> simp_all
    have hprod := prod_one_add (f := z) univ
    rw [powerset_univ] at hprod
    simp only [chi, ← prod_mul_distrib]
    exact hprod.symm.trans (prod_eq_zero (mem_univ i) hz)

lemma inversion (f : Cube m → ℝ) (x : Cube m) :
    f x = ∑ I : Support m, coeff f I * chi I x := by
  calc
    _ = 𝔼 y, (if x = y then (Fintype.card (Cube m) : ℝ) else 0) * f y :=
      (expect_boole_mul f x).symm
    _ = 𝔼 y, (∑ I : Support m, chi I x * chi I y) * f y := by
      simp only [character_kernel]
    _ = _ := by
      simp only [sum_mul, expect_sum_comm, coeff, expect_mul]
      apply sum_congr rfl
      intro I _
      apply expect_congr rfl
      intro y _
      ring

lemma coeff_zero (h : ¬ I ⊆ S) (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    coeff f I = 0 := by
  obtain ⟨i, hi, his⟩ := not_subset.mp h
  apply expect_flip_zero i
  intro x
  have he : f (Gradient.flip i x) = f x := hf _ _ fun j hj => by
    simp [Gradient.flip, show j ≠ i from fun e => his (e ▸ hj)]
  rw [he, chi_flip_of_mem hi, mul_neg]

lemma LocalTerms.expansion (hl : LocalTerms D B f) :
    ∃ F : Finset (Support m), (∀ K ∈ F, K.Nonempty) ∧ (∀ K ∈ F, K.card ≤ D) ∧
      (F.card : ℝ) ≤ B * (2 : ℝ)^D ∧ f = eval (coeff f ∅) F (coeff f) := by
  obtain ⟨n, s, g, hn, hd, hg, hf⟩ := hl
  let T := univ.biUnion fun i => (s i).powerset
  let A := T.erase ∅
  refine ⟨A, fun K hk => nonempty_iff_ne_empty.mpr (mem_erase.mp hk).1, ?_, ?_, ?_⟩
  · intro K hk
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_erase.mp hk).2
    exact (card_le_card (mem_powerset.mp hi)).trans (hd i)
  · have hc : A.card ≤ n * 2^D := by
      calc
        _ ≤ T.card := card_erase_le
        _ ≤ ∑ i, (s i).powerset.card := card_biUnion_le
        _ ≤ ∑ _i : Fin n, 2^D := by
          apply sum_le_sum
          intro i _
          rw [card_powerset]
          exact Nat.pow_le_pow_right (by decide) (hd i)
        _ = _ := by simp
    exact le_trans (by exact_mod_cast hc : (A.card : ℝ) ≤ n * (2 : ℝ)^D)
      (mul_le_mul_of_nonneg_right hn (by positivity))
  · have hzero (K : Support m) (hk : K ∉ T) : coeff f K = 0 := by
      simp only [coeff, hf, sum_mul, expect_sum_comm]
      apply sum_eq_zero
      intro i _
      exact coeff_zero (S := s i) (fun h => hk (mem_biUnion.mpr
        ⟨i, mem_univ _, mem_powerset.mpr h⟩)) (hg i)
    ext x
    rw [inversion f x, ← add_sum_erase _ _ (mem_univ ∅)]
    simp only [eval, chi_empty, mul_one]
    congr 1
    symm
    apply sum_subset
    · intro K hk
      exact mem_erase.mpr ⟨(mem_erase.mp hk).1, mem_univ _⟩
    · intro K hk hka
      rw [hzero K (fun h => hka (mem_erase.mpr ⟨(mem_erase.mp hk).1, h⟩)), zero_mul]

/-- Number of supports containing a specified sign. -/
def freq (F : Finset (Support m)) (i : Fin m) : ℝ :=
  (F.filter fun I => i ∈ I).card

lemma total_freq (F : Finset (Support m)) :
    (∑ i, freq F i) = ∑ I ∈ F, (I.card : ℝ) := by
  simp only [freq, ← sum_boole]
  rw [sum_comm]
  simp

def heavy (F : Finset (Support m)) (R : ℝ) : Support m :=
  univ.filter fun i => R < freq F i

lemma heavy_small {r : ℕ} (hr : 0 < r) (hR : 0 ≤ R)
    (h : (∑ i, freq F i) ≤ r * R) : (heavy F R).card < r := by
  by_contra! hle
  have hx := card_pos.mp (hr.trans_le hle)
  have hlt : (r : ℝ) * R < ∑ i, freq F i := by
    calc
      _ ≤ ((heavy F R).card : ℝ) * R := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hR
      _ = ∑ _i ∈ heavy F R, R := by simp
      _ < ∑ i ∈ heavy F R, freq F i := sum_lt_sum_of_nonempty hx
        fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, freq F i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => Nat.cast_nonneg _
  exact hlt.not_ge h

/-- Only the monomials avoiding the heavy coordinates survive. -/
def retained (F : Finset (Support m)) (X : Support m) :=
  F.filter fun I => Disjoint I X

lemma retained_freq (F : Finset (Support m)) (hR : 0 ≤ R) (i : Fin m) :
    freq (retained F (heavy F R)) i ≤ R := by
  by_cases hi : i ∈ heavy F R
  · have he : ((retained F (heavy F R)).filter fun I => i ∈ I) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨h, h'⟩ := mem_filter.mp hI
      exact disjoint_left.mp (mem_filter.mp h).2 h' hi
    simpa [freq, he] using hR
  · have hl : freq F i ≤ R := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hl
    intro I h
    obtain ⟨hI, hii⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hI).1, hii⟩

/-- Resample coordinates in `X` using the independent string `y`. -/
def replace (X : Support m) (x y : Cube m) : Cube m :=
  fun i => if i ∈ X then y i else x i

lemma replace_chi (X I : Support m) (x : Cube m) :
    (𝔼 y, chi I (replace X x y)) = if Disjoint I X then chi I x else 0 := by
  by_cases h : Disjoint I X
  · rw [ite_eq_left h]
    calc
      _ = 𝔼 _ : Cube m, chi I x := by
        apply expect_congr rfl
        intro y _
        apply prod_congr rfl
        intro i hi
        simp [replace, disjoint_left.mp h hi]
      _ = _ := Fintype.expect_const _
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hx⟩ := not_disjoint_iff.mp h
    apply expect_flip_zero i
    intro y
    have he : replace X x (Gradient.flip i y) = Gradient.flip i (replace X x y) := by
      ext j
      by_cases hj : j = i <;> simp [replace, Gradient.flip, hj, hx]
    rw [he, chi_flip_of_mem hi]

lemma replace_eval (c : ℝ) (F : Finset (Support m)) (a : Support m → ℝ)
    (X : Support m) (x : Cube m) :
    (𝔼 y, eval c F a (replace X x y)) = eval c (retained F X) a x := by
  simp only [eval, retained, expect_add_distrib, Fintype.expect_const, expect_sum_comm,
    ← mul_expect, replace_chi, sum_filter]
  congr 1
  apply sum_congr rfl
  intro I _
  split <;> simp

/-- A lower bound at every string agreeing outside a small set translates
to a mean gain. The threshold is any `R` large enough for the count. -/
lemma LocalTerms.gain {r : ℕ} {t K : ℝ} (hl : LocalTerms D B f)
    (hr : 0 < r) (hR : 1 ≤ R) (hbudget : B * (2 : ℝ)^D * D ≤ r * R)
    (hf : ∀ x, t ≤ f x)
    (hcut : ∀ X : Support m, X.card < r → ∀ x : Cube m,
      (∀ i, i ∉ X → x i = true) → t + K ≤ f x) :
    t + K / (8 * R * (3 : ℝ)^(3*D)) ≤ 𝔼 x, f x := by
  obtain ⟨F, hs, hd, hb, he⟩ := hl.expansion
  have hRpos : 0 < R := by linarith
  let X := heavy F R
  have hx : X.card < r := by
    apply heavy_small hr hRpos.le
    rw [total_freq]
    calc
      _ ≤ ∑ _I ∈ F, (D : ℝ) := sum_le_sum fun I hi => Nat.cast_le.mpr (hd I hi)
      _ = (F.card : ℝ) * D := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans hbudget
  let g := eval (coeff f ∅ - t) (retained F X) (coeff f)
  have hg (x : Cube m) : g x = (𝔼 y, f (replace X x y)) - t := by
    have h := replace_eval (coeff f ∅) F (coeff f) X x
    rw [← he] at h
    rw [h]
    unfold g eval
    ring
  have hpos (x : Cube m) : 0 ≤ g x := by
    rw [hg]
    exact sub_nonneg.mpr (le_expect univ_nonempty fun _ _ => hf _)
  have hval : K ≤ g (fun _ => true) := by
    rw [hg, le_sub_iff_add_le, add_comm]
    apply le_expect univ_nonempty
    intro y _
    exact hcut X hx _ fun i hi => by simp [replace, hi]
  have hs' (I : Support m) (hi : I ∈ retained F X) := hs I (mem_filter.mp hi).1
  have hd' (I : Support m) (hi : I ∈ retained F X) := hd I (mem_filter.mp hi).1
  have hmean : (𝔼 x, g x) = (𝔼 x, f x) - t := by
    unfold g
    rw [mean _ _ hs']
    simp [coeff]
  have hgrad := DirectGradient.gradient hR hs' hd' (retained_freq F hRpos.le) hpos
  rw [add_comm, ← le_sub_iff_add_le, ← hmean]
  exact (div_le_div_of_nonneg_right hval (by positivity)).trans hgrad

/-- The paper's constant `C₂`, uniform over all auxiliary choices. -/
def budget (D : ℕ) (C₁ : ℝ) : ℝ := max 1 (C₁ * D * (2 : ℝ)^D)

lemma budget_pos (D : ℕ) (C₁ : ℝ) : 0 < budget D C₁ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Gain per unit of the support radius before the comparison multiplier. -/
def rate (D : ℕ) (C₁ : ℝ) : ℝ := 1 / (32 * budget D C₁ * (3 : ℝ)^(3*D))

lemma rate_pos (D : ℕ) (C₁ : ℝ) : 0 < rate D C₁ := by
  have := budget_pos D C₁
  unfold rate
  positivity

/-- Use `R = C₂ n / r` to obtain the linear gain for a fixed auxiliary choice. -/
lemma LocalTerms.spread {n r : ℕ} {C₁ t : ℝ}
    (hl : LocalTerms D (C₁ * n) f) (hr : 0 < r) (hrn : r ≤ n)
    (hf : ∀ x, t ≤ f x)
    (hcut : ∀ X : Support m, X.card < r → ∀ x : Cube m,
      (∀ i, i ∉ X → x i = true) → t + (n : ℝ)/4 ≤ f x) :
    t + rate D C₁ * r ≤ 𝔼 x, f x := by
  let R := budget D C₁ * n / r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hr.trans_le hrn
  have hb := budget_pos D C₁
  have hR : 1 ≤ R := by
    apply (one_le_div hr').mpr
    exact (Nat.cast_le.mpr hrn).trans
      (le_mul_of_one_le_left hn'.le (le_max_left _ _))
  have hbudget : C₁ * n * (2 : ℝ)^D * D ≤ r * R := by
    calc
      _ = C₁ * D * (2 : ℝ)^D * n := by ring
      _ ≤ budget D C₁ * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le
      _ = _ := by unfold R; field_simp
  have he : rate D C₁ * r = (n : ℝ)/4 / (8 * R * (3 : ℝ)^(3*D)) := by
    unfold rate R
    field_simp
    norm_num
  rw [he]
  exact hl.gain hr hR hbudget hf hcut

end
end Tuza.Spread

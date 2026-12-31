import Tuza.DirectGradientMoments

/-! # Lemma 23.4. Independent replacement of coordinates

For the original signs x, prescribe *all* targets z before sampling
the mask y. The mass of a mask is a product of Bernoulli weights.
Conditionally on x and z, independence lets us multiply the expected
new signs on each monomial. Expand this product and separate the terms
of order zero and one from the error of order at least two.
-/

namespace Tuza.DirectGradient
open Finset Tuza.Signs Tuza.Gradient
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {m D : ℕ} {F : Finset (Support m)} {I J : Support m} {a : Support m → ℝ}
  {ρ c : ℝ}

def coin (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1 - ρ

def weight (ρ : ℝ) (y : Cube m) := ∏ i, coin ρ (y i)

def replace (x z y : Cube m) : Cube m := fun i => if y i then z i else x i

/-- The expected change at a single coordinate, conditional on x and z. -/
def change (ρ : ℝ) (x z : Cube m) (i : Fin m) :=
  ρ * (signAt z i - signAt x i)

lemma weight_nonneg (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (y : Cube m) : 0 ≤ weight ρ y := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact h₀
  exact sub_nonneg.mpr h₁

lemma weight_sum (m : ℕ) (ρ : ℝ) : (∑ y : Cube m, weight ρ y) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun _ : Fin m => coin ρ)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  simp [coin]

lemma abs_change (h₀ : 0 ≤ ρ) (x z : Cube m) (i : Fin m) :
    |change ρ x z i| ≤ 2 * ρ := by
  rw [change, abs_mul, abs_of_nonneg h₀, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  simpa [one_add_one_eq_two] using (abs_sub (signAt z i) (signAt x i))

/-- The expected value of χᵢ after replacement factors into its coordinate means. -/
lemma replaced_character (ρ : ℝ) (x z : Cube m) (I : Support m) :
    (∑ y : Cube m, weight ρ y * chi I (replace x z y)) =
      ∏ i ∈ I, (change ρ x z i + signAt x i) := by
  let u (i : Fin m) (b : Bool) : ℝ :=
    coin ρ b * (if i ∈ I then (if b then signAt z i else signAt x i) else 1)
  have he (y : Cube m) : weight ρ y * chi I (replace x z y) = ∏ i, u i (y i) := by
    simp only [u, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter]
    apply congrArg (weight ρ y * ·)
    apply prod_congr rfl
    intro i _
    cases h : y i <;> simp [replace, h, signAt]
  have hu (i : Fin m) : (∑ b, u i b) =
      if i ∈ I then change ρ x z i + signAt x i else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ I <;> simp [u, hi, coin, change]
    ring
  simp only [he, ← Fintype.prod_sum u, hu, ← prod_filter, filter_mem_eq_inter, univ_inter]

/-- Summing the weighted values of the polynomial over all replacement masks. -/
lemma replaced_mean (ρ c : ℝ) (F : Finset (Support m)) (a : Support m → ℝ) (x z : Cube m) :
    (∑ y : Cube m, weight ρ y * eval c F a (replace x z y)) =
      c + ∑ I ∈ F, a I * ∏ i ∈ I, (change ρ x z i + signAt x i) := by
  simp only [eval, mul_add, mul_sum, sum_add_distrib]
  rw [← sum_mul, weight_sum, one_mul, sum_comm]
  congr 1
  apply sum_congr rfl
  intro I _
  rw [← replaced_character, mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- On each subset with at least two changed factors, keep only two
powers of ρ. The other factors have absolute value at most 2. -/
private lemma subset_error (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (x z : Cube m)
    (I J : Support m) (hJ : 2 ≤ J.card) :
    |(∏ i ∈ J, change ρ x z i) * chi (I \ J) x| ≤ 2^J.card * ρ^2 := by
  rw [abs_mul, chi_abs, mul_one, Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ J, (2 * ρ) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_change h₀ x z i)
    _ = (2 : ℝ)^J.card * ρ^J.card := by rw [prod_const, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀ h₁ hJ) (by positivity)

/-- The binomial sum over all subsets is 3 to the power |I|. -/
private lemma subset_sum (I : Support m) :
    (∑ J ∈ I.powerset, (2 : ℝ)^J.card) = 3^I.card := by
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
    (prod_one_add (f := fun _ => (2 : ℝ)) I).symm

lemma character_error (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (x z : Cube m) (hd : I.card ≤ D) :
    |(∏ i ∈ I, (change ρ x z i + signAt x i)) - chi I x -
      ∑ i ∈ I, change ρ x z i * chi (I.erase i) x| ≤ (3 : ℝ)^D * ρ^2 := by
  let f (J : Support m) := (∏ i ∈ J, change ρ x z i) * chi (I \ J) x
  have parts (k : ℕ) : (I.powerset.filter fun J => J.card = k) = I.powersetCard k := by
    ext J
    simp
  have hz : (∑ J ∈ I.powerset, if J.card = 0 then f J else 0) = chi I x := by
    rw [← sum_filter, parts, powersetCard_zero]
    simp [f]
  have ho : (∑ J ∈ I.powerset, if J.card = 1 then f J else 0) =
      ∑ i ∈ I, change ρ x z i * chi (I.erase i) x := by
    rw [← sum_filter, parts, powersetCard_one, sum_map]
    simp [f, sdiff_singleton_eq_erase]
  have he : (∏ i ∈ I, (change ρ x z i + signAt x i)) = ∑ J ∈ I.powerset, f J :=
    prod_add _ _ _
  rw [he, ← hz, ← ho, ← sum_sub_distrib, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ J ∈ I.powerset, (2 : ℝ)^J.card * ρ^2 := by
      apply sum_le_sum
      intro J _
      by_cases h : J.card = 0
      · simp [h]; positivity
      by_cases k : J.card = 1
      · simp [k]; positivity
      simp only [ite_eq_right h, ite_eq_right k, sub_zero]
      exact subset_error h₀ h₁ x z I J (by omega)
    _ = (3 : ℝ)^I.card * ρ^2 := by rw [← sum_mul, subset_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (sq_nonneg _)

/-- Grouping all first-order terms by the coordinate that changes. -/
private lemma first_order (ρ : ℝ) (F : Finset (Support m)) (a : Support m → ℝ)
    (x z : Cube m) :
    (∑ I ∈ F, a I * ∑ i ∈ I, change ρ x z i * chi (I.erase i) x) =
      ∑ i : Fin m, change ρ x z i * slope F a i x := by
  simp only [slope, mul_sum, sum_filter, mul_ite, mul_zero]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro I _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun i _ => by ring

/-- The conditional estimate holds for any simultaneous targets z. -/
lemma conditional_bound (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (x z : Cube m)
    (hd : ∀ I ∈ F, I.card ≤ D) (c : ℝ) (a : Support m → ℝ) :
    (∑ y : Cube m, weight ρ y * eval c F a (replace x z y)) ≤
      eval c F a x + (∑ i : Fin m, change ρ x z i * slope F a i x) +
        (3 : ℝ)^D * ρ^2 * mass F a := by
  have hs : (∑ I ∈ F, a I * ∏ i ∈ I, (change ρ x z i + signAt x i)) ≤
      ∑ I ∈ F, (a I * chi I x +
        a I * (∑ i ∈ I, change ρ x z i * chi (I.erase i) x) + 3^D * ρ^2 * |a I|) := by
    apply sum_le_sum
    intro I hI
    have hb := character_error h₀ h₁ x z (hd I hI)
    have he := mul_le_mul_of_nonneg_right hb (abs_nonneg (a I))
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, first_order] at hs
  rw [replaced_mean, eval, mass]
  linarith only [hs]

/-- The target is −sgn(vᵢ(x)), with sgn(0) = 1. It uses the original signs. -/
def target (F : Finset (Support m)) (a : Support m → ℝ) (x : Cube m) : Cube m :=
  fun i => decide (slope F a i x < 0)

lemma descent (ρ : ℝ) (F : Finset (Support m)) (a : Support m → ℝ)
    (x : Cube m) (i : Fin m) :
    change ρ x (target F a x) i * slope F a i x =
      -(ρ * (|slope F a i x| + signAt x i * slope F a i x)) := by
  have ht : signAt (target F a x) i * slope F a i x = -|slope F a i x| := by
    by_cases hn : slope F a i x < 0
    · simp [signAt, target, hn, abs_of_neg hn]
    simp [signAt, target, hn, abs_of_nonneg (le_of_not_gt hn)]
  rw [change, mul_assoc, sub_mul, ht]
  ring

lemma mean_descent (ρ : ℝ) (F : Finset (Support m)) (a : Support m → ℝ) :
    (𝔼 x, ∑ i : Fin m, change ρ x (target F a x) i * slope F a i x) =
      -(ρ * totalSlope F a) := by
  simp only [descent, expect_sum_comm, expect_neg_distrib, ← mul_expect, expect_add_distrib,
    mean_sign_slope, add_zero, sum_neg_distrib, ← mul_sum, totalSlope]

/-- The replacement experiment gives the inequality before choosing ρ. -/
lemma replacement (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hs : ∀ I ∈ F, I.Nonempty) (hd : ∀ I ∈ F, I.card ≤ D)
    (hg : ∀ x, 0 ≤ eval c F a x) :
    0 ≤ c - ρ * totalSlope F a + (3 : ℝ)^D * ρ^2 * mass F a := by
  have havg : 0 ≤ 𝔼 x, (eval c F a x +
      (∑ i : Fin m, change ρ x (target F a x) i * slope F a i x) +
      (3 : ℝ)^D * ρ^2 * mass F a) := by
    apply expect_nonneg
    intro x _
    exact (sum_nonneg fun y _ => mul_nonneg (weight_nonneg h₀ h₁ y) (hg _)).trans
      (conditional_bound h₀ h₁ x (target F a x) hd c a)
  rw [expect_add_distrib, expect_add_distrib, mean c a hs, mean_descent, Fintype.expect_const,
    ← sub_eq_add_neg] at havg
  exact havg

end
end Tuza.DirectGradient

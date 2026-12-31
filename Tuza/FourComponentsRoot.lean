import Tuza.FourComponents

/-! # The square-root correction on mixed triangle components -/
namespace Tuza
open Finset Components
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

omit [Fintype V] in
theorem small_strict170127
    (h : 20 * rounded170127 J + 16 * deficit J < 49 * nu J) :
    nu J ≤ 44 := by
  have hb := (best_optimal J).deficit_le_books
  rw [← deficit_eq (best_optimal J)] at hb
  have hc : (books (best J)).card ≤ (best J).card := card_le_card (filter_subset _ _)
  have hd : 4 * deficit J ≤ nu J := by
    rw [deficit] at hb ⊢
    omega
  have hh : 170127 * nu J - 56937 * deficit J < (rounded170127 J + 1) * 68600 := by
    rw [← Nat.div_lt_iff_lt_mul (by decide : 0 < 68600)]
    exact Nat.lt_succ_self _
  omega

private theorem unit_root170127 {n : ℕ} (hn : n ≤ 44) :
    9 * eta 21 * Real.sqrt n ≤ 1 := by
  have hq : Real.sqrt n ≤ 7 := (Real.sqrt_le_left (by norm_num)).mpr (by
    have hh : (n : ℝ) ≤ 44 := by exact_mod_cast hn
    linarith only [hh])
  have h₂ : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₃ : 1 ≤ Real.sqrt (2^21) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
  have hc : 9 * eta 21 ≤ 1/7 := by
    rw [eta,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₄ := mul_le_mul h₂ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 3^21))
      (by positivity) (by positivity)
    exact le_trans (by norm_num : (9:ℝ) * 1 ≤ 1/7 * (1 * (3^21 * 1)))
      (mul_le_mul_of_nonneg_left h₄ (by norm_num))
  exact (mul_le_mul hc hq (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

omit [Fintype V] in
private theorem components_sqrt (A : GroupFamily (Sym2 V)) :
    Real.sqrt (∑ J ∈ A, (nu J : ℝ)) ≤ ∑ J ∈ A, Real.sqrt (nu J) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert J A hn ih =>
    rw [sum_insert hn,sum_insert hn]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [Real.sqrt_le_left (by positivity),add_sq,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith only [show (0:ℝ) ≤ 2 * Real.sqrt (nu J) *
      Real.sqrt (∑ I ∈ A, (nu I : ℝ)) by positivity]

/-- Theorem 23.3 with its original constant, permitting components with
anchored books satisfying the rounded arithmetic test. -/
theorem component_root170127 (H : ∀ J ∈ parts (triangles G), Strict170127 J) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  have hd := decomposition (triangles G)
  have h (J) (hj : J ∈ parts (triangles G)) :
      20 * (tau J : ℝ) + 16 * (deficit J : ℝ) + 9 * eta 21 * Real.sqrt (nu J)
        ≤ 49 * (nu J : ℝ) := by
    rcases H J hj with hn|hn
    · have hu := no_anchor_root hn
      rw [coveringNumber,packingNumber,component_triangles hj] at hu
      linarith only [hu]
    have ht := (Nat.cast_le (α := ℝ)).mpr (component_strict170127 hj (H J hj))
    push_cast at ht
    linarith only [ht,unit_root170127 (small_strict170127 hn)]
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  rw [coveringNumber,packingNumber,hd.tau_sum (triangles_triple G),
    hd.nu_sum (triangles_triple G),hd.deficit_sum (triangles_triple G)]
  push_cast
  linarith only [hs,mul_le_mul_of_nonneg_left (components_sqrt (parts (triangles G)))
    rootConstant21_pos.le]

end
end Tuza



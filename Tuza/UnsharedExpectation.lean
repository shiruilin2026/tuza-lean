import Tuza.UnsharedCensus

/-! # Expected number of simultaneously delegated tests and its dyadic discount -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
open Credits (bit halfPow)
open Credits.Priority (key wins_pair)
variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}

def uDrawn (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) :=
  (X.uBills L M i f).filter fun T => X.Delegates X.paidSitesAll (X.uSelected L M w) i T

def uFloor (u : ℕ) : ℚ := max 0 (max (1 - (u:ℚ)/4) (max (3/4 - (u:ℚ)/8) (1/2 - (u:ℚ)/16)))

private theorem u_floor_tangent (n : ℕ) :
    1 - (n:ℚ)/2 ≤ halfPow n ∧ 3/4 - (n:ℚ)/4 ≤ halfPow n ∧ 1/2 - (n:ℚ)/8 ≤ halfPow n := by
  by_cases hn : n ≤ 3
  · interval_cases n <;> decide +kernel
  have hn' : (4:ℚ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hh := Credits.halfPow_nonneg n
  exact ⟨by linarith, by linarith, by linarith⟩

variable (hi' : i ∈ X.outsiders X.paidSitesAll) (H : X.GiantLong i f)
include h hi hi' H

theorem u_expected :
    (𝔼 w, ((X.uDrawn L M i f w).card : ℚ)) ≤ (X.uBills L M i f).card / 2 := by
  have he (w : JointDraw V) :
      ((X.uDrawn L M i f w).card : ℚ) =
        ∑ T ∈ X.uBills L M i f, bit (X.Delegates X.paidSitesAll (X.uSelected L M w) i T) := by
    rw [show ((X.uDrawn L M i f w).card : ℚ) = ∑ _ ∈ X.uDrawn L M i f w, (1:ℚ) by simp]
    rw [uDrawn,sum_filter]
    rfl
  simp only [he]
  rw [expect_sum_comm]
  have hh (T) (ht : T ∈ X.uBills L M i f) :
      (𝔼 w, bit (X.Delegates X.paidSitesAll (X.uSelected L M w) i T)) ≤ 1/2 := by
    have hx := X.u_half h hi L M hi' H (mem_filter.mp ht).1
    simp only [OpenHalf,bit_inverse,expect_sub_distrib,Fintype.expect_const] at hx
    linarith only [hx]
  simpa [div_eq_mul_inv] using sum_le_sum hh

theorem u_discount :
    uFloor (X.uBills L M i f).card ≤ (𝔼 w, halfPow (X.uDrawn L M i f w).card) := by
  have he := X.u_expected h hi L M hi' H
  let n := fun w => (X.uDrawn L M i f w).card
  have h₁ := expect_le_expect (s := univ) (fun w _ => (u_floor_tangent (n w)).1)
  have h₂ := expect_le_expect (s := univ) (fun w _ => (u_floor_tangent (n w)).2.1)
  have h₃ := expect_le_expect (s := univ) (fun w _ => (u_floor_tangent (n w)).2.2)
  simp only [n,expect_sub_distrib,Fintype.expect_const,←expect_div] at h₁ h₂ h₃
  refine max_le (expect_nonneg fun _ _ => Credits.halfPow_nonneg _)
    (max_le ?_ (max_le ?_ ?_))
  · linarith only [he,h₁]
  · linarith only [he,h₂]
  linarith only [he,h₃]

end
end Tuza.ColorPlan.RegularIndex

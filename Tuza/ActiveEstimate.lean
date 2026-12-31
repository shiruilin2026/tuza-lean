import Tuza.ActiveGap

/-! # Estimate with P, O and M priced at their actual designations -/
namespace Tuza
open Finset Components FullCut
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)}
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (X : C.RegularIndex) (hi : C.DistinctInputs)
   (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr

theorem active_group_estimate (D : Finset (Edges V)) {L : ColorPlan.RegularIndex.GroupLaw V}
    {p : ℝ} (hd : D ⊆ X.further.image X.entry) (H : ∀ K P, X.HeadGroup K P D L p) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.activeGap D L + p - 86 * D.card := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hw⟩ := X.active_solution N.optimal hi P D L K hd (H K P)
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  linarith only [hc,hw,hs]

variable [Nonempty V]

theorem active_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.chosenY.card ≤
    392 * (packingNumber G : ℝ) + X.actualGap := by
  have ha := N.active_group_estimate hb hm X hi hr X.pooled X.pooled_sub
    (fun K P => X.active_group N.optimal hi P K)
  have hc : X.pooled.card = X.chosenY.card + X.chosenK.card := card_union_of_disjoint X.no_repeat
  rw [hc,Nat.cast_add] at ha
  linarith only [ha,X.actual_shortfall N.optimal hi]

theorem active_criterion (h : X.actualGap ≤ 14 * C.release.card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.chosenY.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.active_estimate hb hm X hi hr]

theorem active_paid (ha : ∀ i ∈ X.unpaid, X.ActiveOK X.pooled X.bookLaw i) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have hd : X.debt = ∅ := eq_empty_of_forall_notMem fun i hi =>
    (mem_filter.mp hi).2 (ha i (mem_filter.mp hi).1)
  apply N.active_criterion hb hm X hi hr
  refine le_trans X.actual_limit ?_
  rw [hd,card_empty,Nat.cast_zero,mul_zero]
  positivity

end NormalBlocks
end
end Tuza

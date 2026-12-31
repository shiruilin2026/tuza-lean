import Tuza.OrdinarySavings

/-! # Joint estimate with the ordinary designations and the overlap discount -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}

open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr

theorem ordinary_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.residualGap := by
  simpa only [add_sub_cancel_left] using
    N.moved_price hb hm X hi hr (X.ordinary_savings N.optimal hi)

theorem ordinary_criterion (h : X.residualGap ≤ 14 * C.release.card +
    (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.ordinary_estimate hb hm X hi hr]

theorem ordinary_lists (sufficient : ∀ i ∈ X.further,
    X.directCost i ≤ 86 ∨ C.Overlapping (X.entry i) ∨
    (C.Designations (X.entry i) ∧ X.Cooperates X.further i)) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have h0 : X.residualGap ≤ 0 := by
    apply sum_nonpos
    intro i hi'
    apply sub_nonpos.mpr
    unfold ColorPlan.RegularIndex.choicePrice
    rcases sufficient i hi' with hcost|hcost
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by exact_mod_cast hcost))
    refine (min_le_right _ _).trans ?_
    unfold ColorPlan.RegularIndex.patternPrice
    split
    · norm_num
    rename_i hn
    rw [ite_eq_left (hcost.resolve_left hn)]
  apply N.ordinary_criterion hb hm X hi hr
  unfold ColorPlan.RegularIndex.extraCredit
  have hx : (X.closed.card : ℝ) ≤ C.specialSingles.card := by
    exact_mod_cast X.card_closed.trans (card_le_card C.closedStrong_subset)
  linarith [show 0 ≤ (X.sites.card : ℝ) by positivity,
    show 0 ≤ (C.release.card : ℝ) by positivity,show 0 ≤ (X.moveSites.card : ℝ) by positivity,
    show 0 ≤ (X.freeSites.card : ℝ) by positivity,show 0 ≤ (X.latentSites.card : ℝ) by positivity,
    show 0 ≤ (X.closed.card : ℝ) by positivity]

end NormalBlocks
end
end Tuza

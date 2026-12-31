import Tuza.DuoCommonComplete

/-! # Combining the selected rule with the completed common-red case -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers)

include h hi

theorem duo_improved (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (401/4) := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.duo_vacant_selected h hi K P L A hg ho
    exact X.duo_vacant_selected h hi K P L A.swap hg ho
  have hm := nonempty_iff_ne_empty.mpr hg
  by_cases hr : r = t
  · subst t
    exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hm hn) (by norm_num)
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ 401/4 by norm_num)
  rcases A.different_cases h hr hm with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

end RegularIndex
end
end Tuza.ColorPlan

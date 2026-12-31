import Tuza.DuoDirectGrowth
import Tuza.DuoVacantSelected

/-! # A uniform selected-rule bound for all pairs of singleton lists -/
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
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h hi

theorem duo_same_direct (A : C.ShortDuo (X.entry i) e f g r r)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i (203/2) := by
  have hf {T o} (H : C.DuoDuty (X.entry i) T o) : X.HeadBill K P D L i T 18 := by
    obtain ⟨e,he,ht,_⟩ := H.basic
    exact X.duo_any_full h K P D L ht he
  cases A.outcome h hi K hn with
  | stop H =>
    exact X.duo_finish_at K P D L H (X.empty_bill K P D L i) (by norm_num)
  | @one T o B H =>
    have hv : 6 ≤ o.price := by cases o <;> decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (hf B) (by push_cast at hh; linarith only [hh])
  | @two T R o B E H =>
    have hv : 12 ≤ 2 * o.price := by cases o <;> decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (X.duo_common_direct h K P D L A B E)
      (by push_cast at hh ⊢; linarith only [hh])
  | pattern H =>
    obtain ⟨_,_,B,_⟩ := H
    obtain ⟨e,r,he,J,hJ⟩ := B.rules
    exact X.pair_and_long K P D L he J hJ le_rfl
  | prime H =>
    obtain ⟨T,A',R⟩ := H.light h hi K
    exact X.duo_finish_at K P D L R (hf A') (by norm_num [Offer.price,Offer.units])

theorem duo_selected (L : C.KLabels X.shortMembers)
    (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (203/2) := by
  by_cases hr : r = t
  · subst t
    exact X.duo_same_direct h hi K P _ _ A hn
  by_cases hg : C.fullTriangles g = ∅
  · refine X.duo_claim_mono K P _ _ ?_ (show (401:ℝ)/4 ≤ 203/2 by norm_num)
    rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.duo_vacant_selected h hi K P L A hg ho
    exact X.duo_vacant_selected h hi K P L A.swap hg ho
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ 203/2 by norm_num)
  rcases A.different_cases h hr (nonempty_iff_ne_empty.mpr hg) with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

end RegularIndex
end
end Tuza.ColorPlan

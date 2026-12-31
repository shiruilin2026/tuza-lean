import Tuza.DuoForcedCover

/-! # Uniform bound of 98 for the selected law on two singleton lists -/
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

theorem duo_vacant_best (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅)
    (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 98 := by
  by_cases hf : (C.exteriorBases f).card = 0
  · refine X.duo_claim_mono K P _ _ (X.vacant_direct h K P _ _ A hg ?_) (by norm_num)
    rw [hf,show 72 * rate (1 + 0) = 18 by decide +kernel]
    linarith only [duo_rate_cap (1 + (C.exteriorBases e).card)]
  by_cases he : (C.exteriorBases e).card = 1
  · have hf' : (C.exteriorBases f).card = 1 := by omega
    exact X.duo_claim_mono K P _ _ (X.vacant_direct h K P _ _ A hg
      (by rw [he,hf']; decide +kernel)) (by norm_num)
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  obtain ⟨he',_,E,J⟩ := A.both_grow h hi (by omega) (by omega)
  by_cases hf' : (C.exteriorBases f).card = 1
  · by_cases hp : C.DuoPriority (X.entry i) f s
    · exact X.duo_forced_cover h hi K P _ _ A hg he' hf' hp
    exact X.duo_claim_mono K P _ _ (X.duo_three_cap h hi K P L A hg he' hf'
      (fun H => hp H.2.2)) (by norm_num)
  have hf'' : (C.exteriorBases f).card = 2 := by omega
  have M : C.DoubleLinked (X.entry i) e f := by
    rw [←card_exteriorOptions A.single A.left] at he'
    rw [←card_exteriorOptions A.single A.right] at hf''
    exact ⟨A.left,A.right,A.ef.symm,A.doubled h hi (option_two he'.ge) (option_two hf''.ge)⟩
  have R := A.dual_heads (b := 15) h K hg E J B H (by rw [he',hf'']; norm_num)
  exact X.duo_finish_at K P _ _ R (X.join_bill K P _ _
    (X.duo_linked h hi K P L M B.basic (E _ B.basic))
    (X.duo_linked h hi K P L M.flip H.basic (J _ H.basic))) (by norm_num)

theorem duo_best (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 98 := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.duo_vacant_best h hi K P L A hg ho
    exact X.duo_vacant_best h hi K P L A.swap hg ho
  have hm := nonempty_iff_ne_empty.mpr hg
  by_cases hr : r = t
  · subst t
    exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hm hn) (by norm_num)
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ 98 by norm_num)
  rcases A.different_cases h hr hm with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

end RegularIndex
end
end Tuza.ColorPlan


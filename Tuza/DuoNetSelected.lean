import Tuza.DuoNet

/-! # Net prices for a pair with a vacant third list -/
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

variable (M : Contract C)

include h hi

theorem duo_four_net (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 2)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i 88 := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  obtain ⟨_,_,E,J⟩ := A.both_grow h hi he.ge (by omega)
  have N : C.DoubleLinked (X.entry i) e f := by
    rw [←card_exteriorOptions A.single A.left] at he
    rw [←card_exteriorOptions A.single A.right] at hf
    exact ⟨A.left,A.right,A.ef.symm,A.doubled h hi (option_two he.ge) (option_two hf.ge)⟩
  exact X.duo_no_assignment h K P _ _ M A hg E J B H hm (X.join_bill K P _ _
    (X.duo_linked h hi K P L N B.basic (E _ B.basic))
    (X.duo_linked h hi K P L N.flip H.basic (J _ H.basic))) (by rw [he,hf]; norm_num)

theorem duo_net_empty (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅)
    (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i (199/2) := by
  have use98 (H : X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 98) :
      X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i (199/2) :=
    X.contract_net K P _ _ M (X.contract_free K P _ _ M (X.duo_claim_mono K P _ _ H (by norm_num)) hm)
  by_cases hf : (C.exteriorBases f).card = 0
  · refine use98 (X.vacant_direct h K P _ _ A hg ?_)
    rw [hf,show 72 * rate (1 + 0) = 18 by decide +kernel]
    linarith only [duo_rate_cap (1 + (C.exteriorBases e).card)]
  by_cases he : (C.exteriorBases e).card = 1
  · have hf' : (C.exteriorBases f).card = 1 := by omega
    exact use98 (X.vacant_direct h K P _ _ A hg (by rw [he,hf']; decide +kernel))
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  obtain ⟨he',_,E,J⟩ := A.both_grow h hi (by omega) (by omega)
  by_cases hf' : (C.exteriorBases f).card = 1
  · exact X.duo_no_assignment h K P _ _ M A hg E J B H hm (X.join_bill K P _ _
      (X.duo_any_full h K P _ _ B.basic A.left) (X.duo_any_full h K P _ _ H.basic A.right))
      (by rw [he',hf']; norm_num)
  obtain ⟨N,Q,Y,hq,hY,hn⟩ := X.duo_four_net h hi K P L M A hg he' (by omega) hm
  exact ⟨N,Q,Y,hq.trans (by norm_num),hY,hn⟩

theorem duo_net_selected (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i (199/2) := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.duo_net_empty h hi K P L M A hg ho hm
    exact X.duo_net_empty h hi K P L M A.swap hg ho hm
  apply X.contract_net
  refine X.contract_free K P _ _ M ?_ hm
  have hG := nonempty_iff_ne_empty.mpr hg
  by_cases hr : r = s
  · subst s
    exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hG hn) (by norm_num)
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ 199/2 by norm_num)
  rcases A.different_cases h hr hG with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

end RegularIndex
end
end Tuza.ColorPlan

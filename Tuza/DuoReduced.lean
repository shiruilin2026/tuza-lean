import Tuza.DuoNinety

/-! # Two opposing priorities are needed for a net price above 95.75 -/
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


def DuoExpensive (C : ColorPlan G F) (S : Edges V) :=
  ∃ e f g r s, C.ShortDuo S e f g r s ∧ C.fullTriangles g = ∅ ∧
    (C.exteriorBases e).card = 2 ∧ (C.exteriorBases f).card = 1 ∧
    r ≠ s ∧ C.DuoPriority S e r ∧ C.DuoPriority S f s

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers)

include h hi

theorem duo_reduced_sorted (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card)
    (hn : ¬C.IndependentList (X.entry i)) (hx : ¬C.DuoExpensive (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (383/4) := by
  by_cases hl : (C.exteriorBases e).card ≤ 1
  · exact X.duo_both_lean h K P L A hg ho hl hn
  by_cases hf : (C.exteriorBases f).card = 0
  · exact X.duo_claim_mono K P _ _ (X.duo_no_short_growth h hi K P L A hg hf (by omega))
      (by norm_num)
  obtain ⟨he,_,E,J⟩ := A.both_grow h hi (by omega) (by omega)
  by_cases hf' : (C.exteriorBases f).card = 1
  · exact X.duo_claim_mono K P _ _ (X.duo_three_cap h hi K P L A hg he hf'
      (fun H => hx ⟨_,_,_,_,_,A,hg,he,hf',H⟩)) (by norm_num)
  have hf'' : (C.exteriorBases f).card = 2 := by omega
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  have M : C.DoubleLinked (X.entry i) e f := by
    rw [←card_exteriorOptions A.single A.left] at he
    rw [←card_exteriorOptions A.single A.right] at hf''
    exact ⟨A.left,A.right,A.ef.symm,A.doubled h hi (option_two he.ge) (option_two hf''.ge)⟩
  have R := A.dual_heads (b := 15) h K hg E J B H (by rw [he,hf'']; norm_num)
  exact X.duo_finish_at K P _ _ R (X.join_bill K P _ _
    (X.duo_linked h hi K P L M B.basic (E _ B.basic))
    (X.duo_linked h hi K P L M.flip H.basic (J _ H.basic))) (by norm_num)

theorem duo_reduced (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hx : ¬C.DuoExpensive (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (383/4) := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.duo_reduced_sorted h hi K P L A hg ho hn hx
    exact X.duo_reduced_sorted h hi K P L A.swap hg ho hn hx
  have hm := nonempty_iff_ne_empty.mpr hg
  by_cases hr : r = s
  · subst s
    exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hm hn) (by norm_num)
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ 383/4 by norm_num)
  rcases A.different_cases h hr hm with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

theorem duo_net_reduced (M : Contract C) (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i (195/2) := by
  by_cases hx : C.DuoExpensive (X.entry i)
  · obtain ⟨_,_,_,_,_,B,hg,he,hf,_,_,hp⟩ := hx
    exact X.duo_hybrid_net h hi K P _ _ M B hg he hf hp hm
  exact X.contract_net K P _ _ _ (X.contract_free K P _ _ _
    (X.duo_claim_mono K P _ _ (X.duo_reduced h hi K P L A hn hx) (by norm_num)) hm)

end RegularIndex
end
end Tuza.ColorPlan

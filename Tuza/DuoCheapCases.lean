import Tuza.DuoCheapRest

/-! # Local estimates for two singleton basic lists -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L.red L.spoke)

include h hi


theorem duo_head_reduction (hu : i ∈ X.claimPending) (A : C.ShortDuo (X.entry i) e f g r s)
    (hd : ¬ C.DuoExpensive (X.entry i)) (hx : i ∉ X.matchedSites) :
    X.HeadPrices i 92 92 80 ∨ X.HeadPrices i 93 75 80 ∨
      (i ∈ X.duoOpponents ∧ X.PrimePrices i 93 93 75 80) := by
  have hn := (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))).2.2.1
  have HH := X.equal_heads (X.reserve_of_duo h hi A hn hd)
  have light (H : ∀ K P (L : C.KLabels X.shortMembers)
      (N : ShortGrouping X.shortMembers L.red L.spoke),
      X.NetClaim K P X.paidSitesAll (X.reserveSelected L N)
        (fun _ _ _ _ _ _ => False) i 92) : X.HeadPrices i 92 92 80 :=
    fun K P Z N => ⟨H K P Z N,X.paid_net K P _ _ true (H K P Z N),(HH K P Z N).2.2⟩
  by_cases hh : C.fullTriangles g = ∅ ∧ (C.exteriorBases e).card = 1 ∧
      (C.exteriorBases f).card = 1 ∧ ¬ C.HasBasicSpoke e ∧ ¬ C.HasBasicSpoke f
  case neg =>
    exact .inl (light (fun K P Z N =>
      X.duo_remaining h hi K P Z N A hn hd (X.supply_out hu) hx hh))
  obtain ⟨hg,he,hf,he',hf'⟩ := hh
  by_cases hr : C.ExteriorOption f r
  · refine .inl (light (fun K P Z N => X.duo_lean_mono K P _ ?_ (show (91:ℝ) ≤ 92 by norm_num)))
    exact X.duo_shared_single h K P _ _ _ A.swap hg hf he hr he' (fun _ _ _ _ _ => id)
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  have hp := (spoke_or_partner h A.single A.left B.basic).resolve_left (fun H => he' ⟨_,H⟩)
  have hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2 := by omega
  by_cases hq : X.duoCharge i {e,p,r} ≤ 9
  · refine .inl (light ?_)
    intro K P Z N
    apply X.reserve_net_sub K P _ _ Z N (X.reserve_selected Z N)
    exact X.duo_lean_mono K P _ (X.duo_net_receipts h K P _ _ _ A hg hc
      (fun H => (he' H).elim) (fun H => (hf' H).elim) (fun _ _ _ _ _ => id) B J
      (X.join_bill K P _ _ (X.duo_charged h hi Z K P B.basic A.left hp)
        (X.duo_any_full h K P _ _ J.basic A.right))) (by
          have hq' := (Rat.cast_le (K:=ℝ)).mpr hq
          push_cast at hq' ⊢
          linarith only [hq'])
  rw [←card_exteriorOptions A.single A.left] at he
  rw [←card_exteriorOptions A.single A.right] at hf
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (C.exteriorOptions e).card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (C.exteriorOptions f).card by omega)
  have he := mem_exteriorOptions.mp hl
  have hf := mem_exteriorOptions.mp hk
  have hy (K : C.BlockKit) := A.coverage h K hg hc he' hf' B
  rcases X.duo_target h hi B A.left hp A.right A.ef.symm he hf
      (fun h => hr (h ▸ hf)) (lt_of_not_ge hq) with ho|⟨hm,hfree⟩
  · refine .inr (.inl ?_)
    intro K P Z N
    exact ⟨(HH K P Z N).1,X.duo_covered_paid K P _ _ (hy K) ho,(HH K P Z N).2.2⟩
  refine .inr (.inr ⟨hm,?_⟩)
  intro K P Z N
  obtain ⟨a,b,c⟩ := HH K P Z N
  exact ⟨a,b,X.duo_covered_prime K P _ _ (hy K) hfree,c⟩

theorem cheap_duo (hu : i ∈ X.claimPending) (A : C.ShortDuo (X.entry i) e f g r s)
    (hd : ¬ C.DuoExpensive (X.entry i)) :
    ∃ a b c : ℝ, (1-21/176-2/5)*(a-86)+(2/5)*(b-86)+(21/176)*(c-86) ≤
      21/4 + (if i ∈ X.matchedSites then 7/2 else 0) +
        (if i ∈ X.duoOpponents then 7/32 else 0) ∧ X.HeadPrices i a b c := by
  have hn := (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))).2.2.1
  have HH := X.equal_heads (X.reserve_of_duo h hi A hn hd)
  by_cases hx : i ∈ X.matchedSites
  · exact ⟨_,_,_,by rw [ite_eq_left hx]; split <;> norm_num,HH⟩
  rcases X.duo_head_reduction h hi hu A hd hx with H|H|⟨ho,_⟩
  · exact ⟨_,_,_,by split_ifs <;> norm_num,H⟩
  · exact ⟨_,_,_,by split_ifs <;> norm_num,H⟩
  exact ⟨_,_,_,by rw [ite_eq_left ho]; split <;> norm_num,HH⟩

end RegularIndex
end
end Tuza.ColorPlan

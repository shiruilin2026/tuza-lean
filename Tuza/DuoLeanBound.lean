import Tuza.DuoLeanSpoke

/-! # Net price at most 93 after removing the two-priority obstruction -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open Credits (bit halfPow)
open Tuza.Requests (act)
open scoped Classical
namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers) (M : Contract C)

theorem duo_lean_mono {D : Finset (Edges V)} {L : JointDraw V → GroupLaw V}
    {p q : ℝ} (A : X.NetClaim K P D L M i p) (hp : p ≤ q) : X.NetClaim K P D L M i q := by
  obtain ⟨R,Q,B,hq,hB,hR⟩ := A
  exact ⟨R,Q,B,hq.trans hp,hB,hR⟩

include h

theorem lean_receipts (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2)
    (he : C.HasBasicSpoke e → (C.exteriorBases e).card = 0)
    (hf : C.HasBasicSpoke f → (C.exteriorBases f).card = 0)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i 93 := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  let U := C.exteriorBases e ∪ C.exteriorBases f
  have hU : ∀ T ∈ U, C.LightEligible (X.entry i) T := by
    intro T ht
    rcases mem_union.mp ht with h₁|h₂
    · exact ⟨e,A.left,h₁,fun h => notMem_empty _ (card_eq_zero.mp (he h) ▸ h₁)⟩
    exact ⟨f,A.right,h₂,fun h => notMem_empty _ (card_eq_zero.mp (hf h) ▸ h₂)⟩
  obtain ⟨R,hR,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hU
  refine ⟨R,X.fixed_home K P _ _ M R.netFee rfl R hr (fun _ => ∅)
    (A.empty_tail h K hg).home_at (X.join_bill K P _ _
      (X.duo_any_full h K P _ _ B.basic A.left) (X.duo_any_full h K P _ _ J.basic A.right))
      (fun w t b c T h => (hm w t b c T h).elim) ?_ ?_⟩
  · intro σ c T d k I _ hu _
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rcases A.duo_old h.feasible I hu B with rfl|hh
      · exact .inr (.inl (.inl ⟨rfl,rfl⟩))
      exact .inl (hd K σ c T (mem_union_left _ hh) hu)
    · rcases A.swap.duo_old h.feasible I hu J with rfl|hh
      · exact .inr (.inl (.inr ⟨rfl,rfl⟩))
      exact .inl (hd K σ c T (mem_union_right _ hh) hu)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hv : (U.card : ℝ) ≤ 2 := by exact_mod_cast (card_union_le _ _).trans hc
  have hp := (Rat.cast_le (K := ℝ)).mpr hr.net_cap
  rw [hR] at hp
  simp at hp ⊢
  linarith only [hv,hp]

theorem lean_probed (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2)
    (H : C.HasBasicSpoke f) (hf : (C.exteriorBases f).card ≠ 0)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i (367/4) := by
  by_cases he : (C.exteriorBases e).card = 0
  · exact X.duo_lean_mono K P M (X.lean_spoke_alone h K P _ _ M A hg he (by omega) H hm)
      (by norm_num)
  exact X.lean_spoke_shared h K P _ _ M A hg (by omega) (by omega) H hm

include hi

theorem lean_large (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (hf : (C.exteriorBases f).card = 0) (he : 3 ≤ (C.exteriorBases e).card) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 89 := by
  obtain ⟨q,B⟩ := A.second.basic.primary
  have hS : C.OnlySingles (X.entry i) f := fun _ ht => A.multi_second h (by omega) ht
  have hn := hS.free h.feasible A.single A.right
  have H : C.DuoDuty (X.entry i) {f,q,s} .large :=
    ⟨⟨f,A.right,B.basic,.inr (.inl ⟨rfl,_,_,_,_,A,he⟩)⟩,hS _ B.basic⟩
  have hp := (Rat.cast_le (K:=ℝ)).mpr (X.duo_discount_cap h hi H (by decide +kernel))
  refine X.duo_finish_at K P _ _ (A.one_lit h K hg B hn (z := 6) ?_)
    (X.duo_actual h hi L K P H) ?_
  · rw [hf]
    norm_num
    linarith only [duo_rate_cap (1 + (C.exteriorBases e).card)]
  push_cast at hp ⊢
  linarith only [hp]

theorem lean_rich (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card)
    (hc : 3 ≤ (C.exteriorBases e).card + (C.exteriorBases f).card)
    (hx : ¬C.DuoExpensive (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (365/4) := by
  by_cases hf : (C.exteriorBases f).card = 0
  · exact X.duo_claim_mono K P _ _ (X.lean_large h hi K P L A hg hf (by omega)) (by norm_num)
  obtain ⟨he,_,E,J⟩ := A.both_grow h hi (by omega) (by omega)
  by_cases hf' : (C.exteriorBases f).card = 1
  · exact X.duo_three_cap h hi K P L A hg he hf' (fun H => hx ⟨_,_,_,_,_,A,hg,he,hf',H⟩)
  have hf'' : (C.exteriorBases f).card = 2 := by omega
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  have J' : C.DoubleLinked (X.entry i) e f := by
    rw [←card_exteriorOptions A.single A.left] at he
    rw [←card_exteriorOptions A.single A.right] at hf''
    exact ⟨A.left,A.right,A.ef.symm,A.doubled h hi (option_two he.ge) (option_two hf''.ge)⟩
  have R := A.dual_heads (b := 15) h K hg E J B H (by rw [he,hf'']; norm_num)
  exact X.duo_finish_at K P _ _ R (X.join_bill K P _ _
    (X.duo_linked h hi K P L J' B.basic (E _ B.basic))
    (X.duo_linked h hi K P L J'.flip H.basic (J _ H.basic))) (by norm_num)

theorem duo_lean_bound (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hx : ¬C.DuoExpensive (X.entry i))
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P X.paidSitesAll (X.selectedRule L) M i 93 := by
  by_cases hg : C.fullTriangles g = ∅
  · by_cases hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2
    · by_cases he : C.HasBasicSpoke e → (C.exteriorBases e).card = 0
      · by_cases hf : C.HasBasicSpoke f → (C.exteriorBases f).card = 0
        · exact X.lean_receipts h K P L M A hg hc he hf hm
        push Not at hf
        exact X.duo_lean_mono K P M (X.lean_probed h K P L M A hg hc hf.1 hf.2 hm) (by norm_num)
      push Not at he
      exact X.duo_lean_mono K P M (X.lean_probed h K P L M A.swap hg (by omega) he.1 he.2 hm)
        (by norm_num)
    refine X.contract_net K P _ _ M (X.contract_free K P _ _ M
      (X.duo_claim_mono K P _ _ ?_ (show (365:ℝ)/4 ≤ 93 by norm_num)) hm)
    rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.lean_rich h hi K P L A hg ho (by omega) hx
    exact X.lean_rich h hi K P L A.swap hg ho (by omega) hx
  have hh := nonempty_iff_ne_empty.mpr hg
  refine X.contract_net K P _ _ M (X.contract_free K P _ _ M ?_ hm)
  by_cases hr : r = s
  · subst s
    exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hh hn) (by norm_num)
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ 93 by norm_num)
  rcases A.different_cases h hr hh with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

end RegularIndex
end
end Tuza.ColorPlan

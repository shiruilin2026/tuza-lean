import Tuza.DuoObstruction

/-! # Three exterior additions and their two priority opponents -/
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


theorem duo_charge_cap (i : Fin (singleCount F)) (T : Edges V) :
    X.duoCharge i T ≤ 18 := by
  unfold duoCharge
  split <;> try norm_num
  split <;> try norm_num
  split <;> try norm_num
  split <;> norm_num

include h hi

theorem duo_priority_prices (A : C.ShortDuo (X.entry i) e f g r s)
    (he : 2 ≤ (C.exteriorBases e).card) (hf : 1 ≤ (C.exteriorBases f).card)
    (B : C.Primary e p r) (H : C.Primary f q s) :
    (9 < X.duoCharge i {e,p,r} → C.DuoPriority (X.entry i) e r) ∧
    (9 < X.duoCharge i {f,q,s} → C.DuoPriority (X.entry i) f s) := by
  obtain ⟨_,_,E,J⟩ := A.both_grow h hi he hf
  have h₂ := he
  rw [←card_exteriorOptions A.single A.left] at h₂
  refine ⟨X.duo_priority h hi B A.left (E _ B.basic)
    (fun _ _ _ => A.shared_guard_left h hi he hf) ?_,
    X.duo_priority h hi H A.right (J _ H.basic)
    (fun _ _ _ => A.guard h hi (option_two h₂)) ?_⟩
  · intro T b t V
    exact A.shared_noY_left h hi he hf V
  intro T b t V
  exact A.shared_noY_right h hi he V

theorem duo_three_cost (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 1)
    (B : C.Primary e p r) (H : C.Primary f q s) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i
      (257/4 + (↑(X.duoCharge i {e,p,r} + X.duoCharge i {f,q,s}) : ℝ)) := by
  obtain ⟨_,_,E,J⟩ := A.both_grow h hi he.ge hf.ge
  have R := A.dual_heads (b := 87/4) h K hg E J B H (by rw [he,hf]; norm_num)
  refine X.duo_finish_at K P _ _ R (X.join_bill K P _ _
    (X.duo_charged h hi L K P B.basic A.left (E _ B.basic))
    (X.duo_charged h hi L K P H.basic A.right (J _ H.basic))) ?_
  push_cast
  linarith

theorem duo_three_cap (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 1)
    (hn : ¬(r ≠ s ∧ C.DuoPriority (X.entry i) e r ∧ C.DuoPriority (X.entry i) f s)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (365/4) := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  by_cases hr : r = s
  · subst s
    obtain ⟨_,_,E,J⟩ := A.both_grow h hi he.ge hf.ge
    have R := A.dual_heads (b := 87/4) h K hg E J B H (by rw [he,hf]; norm_num)
    exact X.duo_finish_at K P _ _ R (X.duo_joint_direct K P _ _
      ⟨_,_,B.payment h H A.single A.left A.right A.ef⟩) (by norm_num)
  have hh := X.duo_priority_prices h hi A he.ge hf.ge B H
  have qp : X.duoCharge i {e,p,r} + X.duoCharge i {f,q,s} ≤ 27 := by
    by_cases hp : 9 < X.duoCharge i {e,p,r}
    · have hq : ¬9 < X.duoCharge i {f,q,s} := fun hq => hn ⟨hr,hh.1 hp,hh.2 hq⟩
      linarith only [hq,X.duo_charge_cap i {e,p,r}]
    linarith only [hp,X.duo_charge_cap i {f,q,s}]
  have hq := (Rat.cast_le (K := ℝ)).mpr qp
  refine X.duo_claim_mono K P _ _ (X.duo_three_cost h hi K P L A hg he hf B H) ?_
  rw [Rat.cast_ofNat] at hq
  linarith only [hq]

theorem duo_three_free (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 1)
    (hn : ¬C.DuoPriority (X.entry i) e r) (hn' : ¬C.DuoPriority (X.entry i) f s) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (329/4) := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,H⟩ := A.second.basic.primary
  have hh := X.duo_priority_prices h hi A he.ge hf.ge B H
  have qp := add_le_add (le_of_not_gt (mt hh.1 hn)) (le_of_not_gt (mt hh.2 hn'))
  have hq := (Rat.cast_le (K := ℝ)).mpr qp
  refine X.duo_claim_mono K P _ _ (X.duo_three_cost h hi K P L A hg he hf B H) ?_
  norm_num only [Rat.cast_add,Rat.cast_ofNat] at hq ⊢
  linarith only [hq]

end RegularIndex
end
end Tuza.ColorPlan

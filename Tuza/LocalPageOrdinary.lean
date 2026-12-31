import Tuza.LocalTeamEstimate

/-! # Ordinary page policies with bounded heads supports -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V))
variable (W : JointDraw V → GroupLaw V)
variable {E : Finset (Edges V)} {L M : GroupLaw V}
variable {B : Finset (Edges V)} {R Z : Edges V}

theorem OnBill.named_local {X : C.RegularIndex} {P : X.Plans} {D : Finset (Edges V)}
    (H : X.OnBill P D L i p)
    (hn : C.NamedHeads (X.entry i) B) (hc : B.card * 3 ≤ d) :
    X.LocalOnBill P D L i p d 1 := by
  obtain ⟨Q, A, hp, ha⟩ := H
  choose M hM hm using fun s => (trace_local G B).cheapest (A true s)
  let Y : SplitPurchase V := fun b s => if b then M s else A false s
  refine LocalOnBill.of_size (B := Y) (Q := Q) ?_ ?_
    (fun s => ((hM s).mono hc).map Finset.card)
  · refine le_trans (add_le_add le_rfl (Rat.cast_le.mpr ?_)) hp
    apply price_mono
    rintro (_|_) s c
    · exact le_rfl
    exact Nat.cast_le.mpr (hm s c).1
  intro K b σ c s T e k I hd hu hh
  cases b
  · exact ha K false σ c s T e k I hd hu hh
  obtain ⟨t, ht, heq⟩ := (hm s c).2
  have hs := trace_secured I.1 (hn K σ c T e k I hu) ht K σ
  exact ha K true σ t s T e k I hd (fun h => hu (hs.mp h))
    (heq ▸ (show Disjoint T (M s c) from hh))

theorem PageBill.named_local {X : C.RegularIndex} {P : X.Plans} {D : Finset (Edges V)}
    {W : JointDraw V → GroupLaw V} (H : X.PageBill P D W i p)
    (hn : C.NamedHeads (X.entry i) B) (hc : B.card * 3 ≤ d) :
    X.LocalPageBill P D W i p d 1 := by
  obtain ⟨q, hq, hW⟩ := H
  exact ⟨q, hq, fun w => (hW w).named_local hn hc⟩

include h

theorem paired_bill_local {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q)
    (A : C.LocalConsent (X.entry i) (X.pairedConsent D i Q) p d) :
    X.LocalPageBill P D W i q d 1 := by
  obtain ⟨B, hb, hl, hc⟩ := A
  refine ⟨fun _ => q, by simp, fun w => LocalOnBill.of_size (Q := Q) (B := B)
    ((add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H) ?_ (fun s => (hl s).map Finset.card)⟩
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hp, ⟨hf, hg⟩, hE⟩ := hc K b σ c s T e k I hn hs
  refine ⟨hf, fun ht => ⟨(X.adjacent_iff h I hp ht).mpr
    (fun hh => by simpa [Near] using hE I hd hh), ?_⟩⟩
  by_cases hm : X.Near D i T
  · rw [ite_eq_left hm]
    exact .inl (by simpa [poolGate, poolType, ht, hm, issued, allow] using hg)
  rw [ite_eq_right hm]
  simpa [poolGate, poolType, ht, hm, grants, splitRule] using hg

include hi

theorem page_ordinary_local (A : X.KeptPatterns i) (H : X.FullOffer D W i) :
    X.LocalPageBill P D W i 86 12 1 := by
  rcases A with ⟨T, R, A, E, B⟩|⟨T, A, E⟩|⟨T, R, U, Z, e, r, A, M, hz⟩
  · obtain ⟨Q, hQ, hT, hU⟩ := X.route_pair h hi P i T R true true
    obtain ⟨_, _, _, ⟨_, _, J⟩, _⟩ := A.rules
    refine X.paired_bill_local h P D W ?_ (A.local_pay (X.pairedConsent D i Q) _ _ _ _ J.distinct
      (X.paired_full D Q E (fun c => hT c (.inl rfl)))
      (X.paired_full D Q B (fun c => hU c (.inl rfl))))
    rw [X.pool_fee, X.pool_fee]
    push_cast at hQ ⊢
    linarith only [hQ]
  · obtain ⟨Q, hQ, hT⟩ := X.designation_order h hi P i T true
    have hA : X.pairedConsent D i Q T = X.poolGate D i T :=
      X.paired_full D Q E fun c => hT c (.inl rfl)
    have hg := X.pool_gain D i T
    rw [← hA] at hg
    refine X.paired_bill_local h P D W ?_ (A.local_pay (X.pairedConsent D i Q) hg)
    push_cast
    linarith only [hQ]
  refine (X.page_M h hi P D W A M H hz).named_local (A.named h) ?_
  have := card_insert_le T ({R, U, Z} : Finset _)
  have := card_insert_le R ({U, Z} : Finset _)
  have : ({U, Z} : Finset _).card ≤ 2 := card_le_two
  omega

end
end Tuza.ColorPlan.RegularIndex

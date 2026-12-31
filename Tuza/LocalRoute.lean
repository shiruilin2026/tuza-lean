import Tuza.LocalDirect
import Tuza.RouteTotal

/-! # Supplying regular orders while keeping a local heads charge (§§14 and 23) -/

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q L M : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) {R Z : Edges V}

def LocalAuthorized (P : X.Plans) (i : Fin (singleCount F)) (q : ℝ) (d : ℕ) :=
  ∃ Q A, X.totalOrders P Q + (Tuza.Requests.bill A : ℝ) ≤ q ∧ X.Authorizes i Q A ∧
    ∀ s, Cut.Reads d (fun c => (A true s c).card)

theorem authorized_of_consent (E : X.Eligible i) {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q) (A : C.LocalConsent (X.entry i) (X.routed i Q) p d) :
    X.LocalAuthorized P i q d := by
  obtain ⟨B, hb, hl, hc⟩ := A
  refine ⟨Q, B, (add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H, ?_, fun s => (hl s).map Finset.card⟩
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨hp, hf, hg⟩ := hc K b σ c s T e k I hn hdis
  refine ⟨hf, fun ht => ⟨E I hd hp ht, ?_⟩⟩
  simpa only [permit, issuedType, ite_eq_right ht, grants, splitRule] using hg

theorem LocalShare.relax {X : C.RegularIndex} (H : X.LocalShare U i p d) (hp : p ≤ q)
    (hd : d ≤ a) : X.LocalShare U i q a := by
  obtain ⟨B, hb, hA, h⟩ := H
  exact ⟨B, hb.trans hp, hA, fun s => (h s).mono hd⟩

include h

theorem overlap_local (H : C.Overlapping (X.entry i)) :
    X.LocalShare U i (667 / 8) 12 := by
  have hh := X.overlapping_pay h H
  obtain ⟨e, f, r, D⟩ := H
  refine hh.on_list (C.basicTriangles e ∪ C.basicTriangles f) ?_ ?_ U
  · intro K σ c T g k I _
    rcases D.only I with rfl|rfl
    · exact mem_union_left _ (D.fixed I)
    exact mem_union_right _ (D.fixed' I)
  have h₁ : (C.basicTriangles e).card = 2 := D.two
  have h₂ : (C.basicTriangles f).card = 2 := D.two'
  have := card_union_le (C.basicTriangles e) (C.basicTriangles f)
  omega

theorem direct_reads (i : Fin (singleCount F)) :
    Cut.Reads 21 (C.direct (X.entry i) true) := by
  have hh := triangles_triple G _ ((h.feasible.valid _ (X.entry_single i)).subset
    (mem_singleton_self _))
  have hc : (X.entry i).card * 7 = 21 := by rw [hh]
  rw [← hc]
  refine Cut.Reads.over (X.entry i)
    (fun e => onDemand e (C.partners (X.entry i) e true))
    (fun _ _ => Tests.demand_local partner_tests) _ ?_
  exact fun _ _ h => biUnion_congr rfl h

include hi

theorem share_lower_local (i : Fin (singleCount F)) :
    X.LocalShare U i (X.directPrice i) 21 := by
  unfold directPrice
  rcases le_total 116 (X.directCost i : ℝ) with hle|hle
  · rw [min_eq_left hle]
    let A := X.ordinary h hi i
    refine ⟨fun b _ => A.buy G b, ?_, ?_, fun _ =>
      ((A.head_local G).map Finset.card).mono (by decide)⟩
    · rw [split_expectation, Fintype.expect_const]
      simpa [A, ordinaryPay] using X.ordinary_cost h hi {i}
    intro K b σ c s T e k I hd hn hh
    exact False.elim (X.ordinary_hit h hi K b c σ I ⟨_, I, hd⟩ hn hh)
  rw [min_eq_right hle]
  refine ⟨fun b _ => C.direct (X.entry i) b, ?_, ?_, fun _ => (X.direct_reads h i).map Finset.card⟩
  · rw [split_expectation, Fintype.expect_const]
    have hh (b) := direct_mean (C := C) h.feasible (X.entry_single i) b
    have hp : 72 * (𝔼 c, ((C.direct (X.entry i) true c).card : ℚ)) +
        44 * (𝔼 c, ((C.direct (X.entry i) false c).card : ℚ)) ≤ X.directCost i :=
      add_le_add (mul_le_mul_of_nonneg_left (hh true) (by norm_num))
        (mul_le_mul_of_nonneg_left (hh false) (by norm_num))
    simpa [Fintype.expect_eq_sum_div_card] using (Rat.cast_le (K := ℝ)).mpr hp
  intro K b σ c s T e k I hd hn hh
  exact False.elim (direct_hits h.feasible I hd hn hh)

theorem choose_local (i : Fin (singleCount F)) : X.LocalShare X.further i (X.choicePrice i) 21 := by
  classical
  have H := X.share_lower_local (U := X.further) h hi i
  unfold choicePrice
  rcases le_total (X.directPrice i) (X.patternPrice i) with hw|hw
  · rw [min_eq_left hw]
    exact H
  rw [min_eq_right hw]
  unfold patternPrice
  split
  · rename_i hA
    exact (X.overlap_local h hA).relax le_rfl (by decide)
  split
  · rename_i hd
    exact (X.designated_local h hd.1 hd.2).relax le_rfl (by decide)
  exact H.relax (min_le_left _ _) le_rfl

theorem route_ordinary_local (D : C.Designations (X.entry i)) :
    ∃ (Q : X.Orders) (p : ℚ), X.totalOrders P Q + p ≤ 86 ∧
      C.LocalConsent (X.entry i) (X.routed i Q) p 21 := by
  rcases D with ⟨T, R, D⟩|⟨T, D⟩|⟨T, R, W, Z, e, r, D⟩
  · obtain ⟨Q, hQ, hT, hU⟩ := X.route_pair h hi P i T R true true
    obtain ⟨_, _, _, ⟨_, _, J⟩, _⟩ := D.rules
    obtain ⟨B, hb, hl, hc⟩ := D.local_pay (X.routed i Q) _ _ _ _ J.distinct
      (X.permit_full Q (fun c => hT c (.inl rfl)))
      (X.permit_full Q (fun c => hU c (.inl rfl)))
    refine ⟨Q, _, ?_, B, hb, fun s => (hl s).mono (by decide), hc⟩
    rw [X.permit_fee, X.permit_fee]
    push_cast at hQ ⊢
    linarith only [hQ]
  · obtain ⟨Q, p, hq, A⟩ := X.route_O h hi P D
    obtain ⟨_, _, U, W, Z, _, _, hh⟩ := D.rules
    refine ⟨_, _, hq, A.on_list (U := {T, U, W, Z}) ?_ ?_⟩
    · intro K σ c R g k I _
      simpa using hh I
    have := card_insert_le T ({U, W, Z} : Finset _)
    have := card_insert_le U ({W, Z} : Finset _)
    have : ({W, Z} : Finset _).card ≤ 2 := card_le_two
    omega
  obtain ⟨Q, p, hq, A⟩ := X.route_M h hi P D
  refine ⟨_, _, hq, A.on_list (D.named h) ?_⟩
  have := card_insert_le T ({R, W, Z} : Finset _)
  have := card_insert_le R ({W, Z} : Finset _)
  have : ({W, Z} : Finset _).card ≤ 2 := card_le_two
  omega

theorem authorize_choice_local (i : Fin (singleCount F)) :
    X.LocalAuthorized P i (X.choicePrice i) 21 := by
  obtain ⟨A, ha, hA, hl⟩ := X.choose_local h hi i
  refine ⟨X.noRequests, A, by rw [X.no_orders, zero_add]; exact ha, ?_, hl⟩
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨⟨j, hj, hm, hD, f, r, W⟩, hg⟩ := hA K b σ c s T e k I hd hn hdis
  have ht := X.no_partner_regular h I (X.further_outside hj) hm (X.incident_meets W)
  exact ⟨fun z e f r H => False.elim (ht ⟨z, e, f, r, H⟩),
    fun _ => ⟨⟨j, X.further_outside hj, hm, hD, f, r, W⟩, hg⟩⟩

theorem authorize_local (i : Fin (singleCount F)) :
    X.LocalAuthorized P i (X.routePrice i) 21 := by
  classical
  unfold routePrice
  split
  · rename_i hh
    rcases le_total (86:ℝ) (X.choicePrice i) with hl|hl
    · rw [min_eq_left hl]
      obtain ⟨Q, p, hq, hA⟩ := X.route_ordinary_local h hi P hh.1
      exact X.authorized_of_consent P hh.2 hq hA
    rw [min_eq_right hl]
    exact X.authorize_choice_local h hi P i
  exact X.authorize_choice_local h hi P i

end
end Tuza.ColorPlan.RegularIndex

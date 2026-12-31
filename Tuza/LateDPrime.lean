import Tuza.LateTariffs

/-! # The shared-red request and its spoke alternative (§21)

With different original keys and one new option on the empty
demand, an unchanged opposite short list either gives a fresh
D′ ticket row or admits a direct 83½-unit payment. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Requests
noncomputable section
namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (H : C.BaseKey g r)
include D h H

/-- The shared-red subtype of D′ always uses a fresh extra vertex. -/
theorem dprime (W : C.CommonContact S T e p r) :
    ∃ b x a y, g = s(b, a) ∧ r = s(x, a) ∧ C.ShortMixed b x a y e p r ∧
      ∀ z side, Light C b x z side → z ≠ y := by
  obtain ⟨_, _, hc, ht⟩ := (show C.ExteriorOption g r from ⟨D.first.basic.1, H⟩).triangle
  obtain ⟨b, a, x, rfl, rfl, rfl, _⟩ := named_contact ht rfl
  have hz : TicketOuter G F a x :=
    ⟨triangle_subset_edges G ht (by simp : s(a, x) ∈ _), D.first.basic.1⟩
  have J : C.TicketUse b x a := ⟨⟨_, hc⟩, ⟨_, D.single, D.third⟩, hz.rev⟩
  obtain ⟨y, M⟩ := J.short_mixed h.feasible W D.third hz.out (.inr eq_swap)
  refine ⟨b, x, a, y, rfl, eq_swap, M, ?_⟩
  intro z side L hzy
  subst z
  have hu : C.TicketUse b x y ∨ C.TicketUse x b y := by
    cases side
    · exact .inl L
    exact .inr L
  exact D.eg (M.coincident h hu).1

theorem request_budget {I : Type*} [DecidableEq I] [Fintype I]
    (W : C.CommonContact S T e p r) (N : Tuza.Requests.Neighbor) (i : I) :
    ∃ b x a y, g = s(b, a) ∧ r = s(x, a) ∧ C.ShortMixed b x a y e p r ∧
      ∀ z side, Light C b x z side → z ≠ a →
        ∃ B : Purchase I V, Tuza.Requests.Within B b x a z e p r side (adjusted N).policy i
          (adjusted N).transfer := by
  obtain ⟨b, x, a, y, hg, hr, M, hz⟩ := D.dprime h H W
  refine ⟨_, _, _, _, hg, hr, M, fun z side L hn => ?_⟩
  have hh := fresh_budget h.feasible M L hn (hz z side L) N i
  by_cases hu : N = .priorityC false <;> simpa [adjusted, hu] using hh

theorem spoke_unchanged (B : C.BasicSpoke e T) :
    C.baseTriangles f = ∅ ∧ ∀ q, C.BaseKey g q → q = r := by
  constructor
  · by_contra hn
    obtain ⟨_, A⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr hn)
    exact D.misses h H (.inr (D.swap.spoke_red h B A ▸ A))
  intro q P
  obtain ⟨_, _, L, _⟩ := D.swap.short_spoke B
  obtain ⟨_, _, _, hc, hk, hr, ht⟩ := P
  exact C.base_spoke_class h D.single D.third D.left D.eg.symm ht L.triangle rfl rfl
    hc hr hk L.tag (mem_sdiff.mp L.ordinary.nonbase).1 L.off

end ShortDuo

namespace RegularIndex

theorem duo_spoke (X : C.RegularIndex) {i : Fin (singleCount F)}
    (h : IsOptimal (triangles G) F) (D : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (he : C.fullTriangles e = C.basicTriangles e)
    (B : C.BasicSpoke e T) : X.CanPay {i} (167/2) := by
  obtain ⟨hr, a, _, ht⟩ := D.first.basic
  obtain ⟨_, b, _, hu⟩ := D.second.basic
  obtain ⟨p, _, _, hp⟩ := (show C.ExteriorOption g r from ⟨hr, H⟩).triangle
  have hh := common_red_cost h D.single D.left D.third D.eg ht hp (C := C) (.inl hr)
  let P : Purchase Unit V := fun coin s c =>
    longI Unit f b coin s c ∪ twoRed Unit e a g p r coin s c
  have hcost : Tuza.Requests.bill (twoRed Unit e a g p r) = 87/2 := by
    rw [twoRed, bill_buy, charge_always]
    unfold Tickets.mass at hh
    rw [hh]
    norm_num
  apply (X.pay_from_draw _ P ?_).weaken
  · have hb := bill_union (longI Unit f b) (twoRed Unit e a g p r)
    rw [longI_bill Unit hu, hcost] at hb
    have hm : Tuza.Requests.bill P ≤ 167/2 := by unfold P; linarith only [hb]
    simpa using (Rat.cast_le (K := ℝ)).mpr hm
  intro K coin σ t c j hj U m q I _ hn
  obtain rfl := mem_singleton.mp hj
  have hm := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · obtain ⟨ha, hr⟩ := one_short K coin σ c I hn h.feasible D.single D.first ht he
    exact ⟨r, mem_union_right _ (mem_buy (.inl ha)), hr⟩
  · exact (longI_hit K coin σ c I hn h.feasible D.second hu
      (D.spoke_unchanged h H B).1 Unit t).left
  obtain rfl := (D.spoke_unchanged h H B).2 q (D.gap_color h H I)
  obtain ⟨hr, ha⟩ := I.old_hit hp hr hn
  exact ⟨q, mem_union_right _ (mem_buy (.inr ha)), hr⟩

end RegularIndex
end
end Tuza.ColorPlan

import Tuza.TicketGain

/-! # One common purchase in the exceptional reciprocal pair

On heads the light use pays the base. The reciprocal activations
allow the two short payments to be replaced by their one common
spoke. A possible additional test is handled before the cut.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Credits (PricedBase)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a y b x : V} {D : Tickets.Tests V} {L M B W : Finset V}

theorem ProbeOn.partner (P : C.ProbeOn D a) (h : IsOptimal (triangles G) F)
    (H : C.UseOn D y) (he : D.tip a = y) :
    D.side y = !D.side a ∧ C.NamedSpoke (demandAt D y) s(y,a) (redAt D a) := by
  unfold ProbeOn at P
  rw [he] at P
  unfold UseOn at H
  unfold demandAt redAt
  cases ha : D.side a <;> cases hy : D.side y <;> rw [ha] at P <;> rw [hy] at H
  · exact (P.not_same h H).elim
  · obtain ⟨_,hs,hb⟩ := P.coincidence h H
    exact ⟨rfl,H.single,hs.rev,P.red.out,by simp only [Bool.false_eq_true,↓reduceIte]; rw [pair_comm,← book_sides]; exact hb.1⟩
  · obtain ⟨_,hs,hb⟩ := P.coincidence h H
    exact ⟨rfl,H.single,hs.rev,P.red.out,by simp only [Bool.false_eq_true,↓reduceIte]; rw [pair_comm,← book_sides]; exact hb.1⟩
  exact (P.not_same h H).elim

namespace TicketGroup
variable (J : C.TicketGroup D L M B) (h : IsOptimal (triangles G) F)
include J h

theorem bonus_price (hl : L.card = 2) (hm : M.card = 0) (hb : B.card = 1)
    (v : V → Bool) (hl' : D.b ∉ W) (hr' : D.x ∉ W) (hw : W.card ≤ 1)
    (hd : Disjoint (L ∪ B) W) :
    PricedBase ((D.weight L M B ∅ - 72 * mass (D.bonus (L ∪ B) W v) : ℚ) : ℝ)
      (Credits.C L.card M.card B.card) := by
  have h₁ : D.b ∉ L ∪ B := by
    intro hm
    rcases mem_union.mp hm with hm|hm
    · exact (J.valid h).left _ (mem_union_left _ hm) rfl
    exact (J.fresh h).left _ hm rfl
  have h₂ : D.x ∉ L ∪ B := by
    intro hm
    rcases mem_union.mp hm with hm|hm
    · exact (J.valid h).right _ (mem_union_left _ hm) rfl
    exact (J.fresh h).right _ hm rfl
  have hc := D.bonus_mass v h₁ h₂ hl' hr' hd
    ((card_union_le _ _).trans (by rw [hl,hb])) hw
  have hp := J.basic h
  rw [hl,hm,hb] at hp ⊢
  exact ⟨_,_,.reciprocal,Rat.cast_le.mpr (by linarith only [hp,hc]),le_rfl⟩

theorem simultaneous (ha : a ∈ L) (hy : y ∈ L) (he : D.tip a = y)
    (hb : B.Nonempty) {v : V → Bool} {c : V → Bool} (hc : D.bonus (L ∪ B) W v c) :
    s(D.b,D.x) ∈ D.buy (L ∪ M) (∅ ∪ B) c ∧
    C.NamedSpoke (demandAt D a) s(y,a) (redAt D y) ∧
    C.NamedSpoke (demandAt D y) s(y,a) (redAt D a) ∧
    Simultaneous c (demandAt D a) s(y,a) ∧ Simultaneous c (demandAt D y) s(y,a) := by
  obtain ⟨z,hz⟩ := hb
  have hm := J.probe a (mem_union_left _ ha)
  have hn := J.probe y (mem_union_left _ hy)
  obtain ⟨hs,H⟩ := hm.partner h hn.use he
  have ht := ((J.valid h).pair a (mem_union_left _ ha) (he.symm ▸ mem_union_left _ hy)).1
  rw [he] at ht
  have K := (hn.partner h hm.use ht).2
  rw [eq_swap (a := a) (b := y)] at K
  have hA : D.active a c := hc.1.2 a (mem_union_left _ ha)
  have hY : D.active y c := hc.1.2 y (mem_union_left _ hy)
  have hx : Cut.same c s(y,a) = false := by
    unfold Tickets.Tests.active spin at hA hY
    rw [hs,← hA] at hY
    rw [Cut.same_mk]
    cases h₁ : c D.b <;> cases h₂ : c y <;> cases h₃ : c a <;>
      simp [h₁,h₂,h₃] at hY ⊢
  exact ⟨D.purchase (a := z) c hc.1.1
      (.inr ⟨mem_union_right _ hz,hc.1.2 z (mem_union_right _ hz)⟩),K,H,
    ⟨((activation D a c).mp ⟨hc.1.1,hA⟩).1,hx⟩,
    ⟨((activation D y c).mp ⟨hc.1.1,hY⟩).1,hx⟩⟩

/-- The replacement covers all four contacts with the paid base and
just one additional edge. Even if the payments overlap other purchases,
the accounting is by separate charges. -/
theorem exchange (ha : a ∈ L) (hy : y ∈ L) (he : D.tip a = y)
    (hb : B.Nonempty) {v : V → Bool} {c : V → Bool} (hc : D.bonus (L ∪ B) W v c) :
    ∃ Z : Finset (Sym2 V), Z.card + 1 = 2 ∧
      (∀ u ∈ ({a,y} : Finset V), ¬ Disjoint {demandAt D u,s(D.b,D.x),redAt D u}
        (D.buy (L ∪ M) (∅ ∪ B) c)) ∧
      ∀ u ∈ ({a,y} : Finset V), ∃ f r, C.NamedSpoke (demandAt D u) f r ∧
        Simultaneous c (demandAt D u) f ∧ f ∈ Z := by
  obtain ⟨hp,K,H,hA,hY⟩ := J.simultaneous h ha hy he hb hc
  refine ⟨{s(y,a)},by simp,fun _ _ => not_disjoint_iff.mpr ⟨_,by simp,hp⟩,?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact ⟨_,_,K,hA,mem_singleton_self _⟩
  obtain rfl := mem_singleton.mp hu
  exact ⟨_,_,H,hY,mem_singleton_self _⟩

end TicketGroup
end
end Tuza.ColorPlan

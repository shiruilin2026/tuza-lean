import Tuza.TicketMixedBits

/-! # Applying the class G exception and the mixed ticket estimate -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Credits (PricedBase)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a y w : V} {t : Bool} {D : Tickets.Tests V} {L M B A R I Z : Finset V}

structure MixedOn (C : ColorPlan G F) (D : Tickets.Tests V) (a y w : V) (t : Bool) : Prop
    extends C.FreeUse D a where
  row : if D.side a then C.MixedRow D.x D.b a y w (!t) else C.MixedRow D.b D.x a y w t

namespace MixedOn
variable (P : C.MixedOn D a y w t)
include P

theorem ready (h : IsOptimal (triangles G) F)
    (H : ∀ u ∈ R, C.UseOn D u) (ha : a ∈ R) : D.Ready R a y w := by
  have hu (u) (hu : u ∈ R) :
      C.TicketUse D.b D.x u ∨ C.TicketUse D.x D.b u := by
    have hu' := H u hu
    unfold UseOn at hu'
    split at hu'
    · exact .inr hu'
    exact .inl hu'
  have hl : D.b ∉ R := fun hm => ((H _ hm).away h.feasible).1 rfl
  have hr : D.x ∉ R := fun hm => ((H _ hm).away h.feasible).2 rfl
  have A := P.row
  split at A
  · obtain ⟨hy,hv,_,hw,hw',_,hd⟩ := A.apart h.feasible
    exact ⟨ha,hl,hr,hv,hy,fun hm => A.clear_y (hu _ hm).symm,hw',hw,
      fun hm => A.clear_w h (hu _ hm).symm,hd⟩
  obtain ⟨hy,hv,_,hw,hw',_,hd⟩ := A.apart h.feasible
  exact ⟨ha,hl,hr,hy,hv,fun hm => A.clear_y (hu _ hm),hw,hw',
    fun hm => A.clear_w h (hu _ hm),hd⟩

theorem exception (h : IsFeasible (triangles G) F) {c : V → Bool} (hp : D.discount a y w t c) :
    Simultaneous c (demandAt D a) s(D.b,D.x) ∧
    (∃ f, Simultaneous c s(a,y) f ∧ {s(a,y),f,redAt D a} ∈ triangles G) ∧
    ∃ g, tri a y w ∈ C.baseTriangles s(a,y) ∧ g ∈ tri a y w ∧
      (∃ d, C.Calls g d) ∧ ¬ Simultaneous c s(a,y) g := by
  refine ⟨(activation D a c).mp ⟨hp.1,hp.2.1⟩,?_⟩
  obtain ⟨hc,hx,hy,hw⟩ := hp
  have H := P.row
  unfold Tickets.Tests.cross Tickets.Tests.active spin at *
  unfold redAt
  cases hs : D.side a <;> rw [hs] at H hx hy
  · have hn : c D.b ≠ c D.x := by simpa [ne_comm] using hc
    have ha : c a = c D.x := by
      cases hl : c D.b <;> cases hr : c D.x <;> cases hu : c a <;> simp [hl,hr,hu] at hx hn ⊢
    have hv : c y ≠ c D.x := by
      cases hl : c D.b <;> cases hr : c D.x <;> cases hu : c y <;> simp [hl,hr,hu] at hy hn ⊢
    have J : C.MixedRow D.b D.x a y w t := H
    obtain ⟨ha',hg⟩ := J.discount h c hn ha hv hw
    have had : G.Adj D.x y := h.occupied_edges (in_old_support (mem_sdiff.mp J.long).1)
    exact ⟨⟨_,ha',triangle_mem G (J.xy.adj h) had.symm J.red.adj⟩,hg⟩
  have hn : c D.x ≠ c D.b := by simpa using hc
  have ha : c a = c D.b := by simpa using hx
  have hv : c y ≠ c D.b := by simpa using hy
  have hu : (c w == c D.x) = !t := by
    cases hl : c D.b <;> cases hr : c D.x <;> cases hw' : c w <;>
      cases t <;> simp [hl,hr,hw'] at hn hw ⊢
  have J : C.MixedRow D.x D.b a y w (!t) := H
  obtain ⟨ha',hg⟩ := J.discount h c hn ha hv hu
  have had : G.Adj D.b y := h.occupied_edges (in_old_support (mem_sdiff.mp J.long).1)
  exact ⟨⟨_,ha',triangle_mem G (J.xy.adj h) had.symm J.red.adj⟩,hg⟩

end MixedOn

theorem TicketGroup.mixed_quote (J : C.TicketGroup D L M B) (h : IsOptimal (triangles G) F)
    (P : C.MixedOn D a y w t) (ha : a ∈ Z)
    (H : ∀ u ∈ Z ∪ I, C.FreeUse D u) (hd : Disjoint (L ∪ M ∪ B) (Z ∪ I))
    (hz : Disjoint Z I) :
    PricedBase (D.adjustedCost L M B (Z ∪ I) a y w t)
      ((14 * Z.card + 27/2 * I.card + Credits.C L.card M.card B.card : ℚ) : ℝ) := by
  let R := L ∪ M ∪ B ∪ (Z ∪ I)
  have hu (u) (hu : u ∈ R) : C.UseOn D u := by
    rcases mem_union.mp hu with hu|hu
    · rcases mem_union.mp hu with hu|hu
      · exact (J.probe _ hu).use
      exact (J.light _ hu).use
    exact (H u hu).use
  have ha' : a ∈ Z ∪ I := mem_union_left _ ha
  have hs : L ∪ M ⊆ R := Subset.trans subset_union_left subset_union_left
  have hb : (Z ∪ I) ∪ B ⊆ R := union_subset subset_union_right
    (Subset.trans subset_union_right subset_union_left)
  have hn : a ∉ L ∪ M := fun hm => disjoint_left.mp hd (mem_union_left _ hm) ha'
  have hj := D.drop (P.ready h hu (mem_union_right _ ha')) t hs hb hn ha'
  have hg : 1 ≤ Z.card := card_pos.mpr ⟨_,ha⟩
  have hc : R.card + 2 = 3 + (Z.card + I.card + L.card + M.card + B.card - 1) := by
    unfold R
    rw [card_union_of_disjoint hd,card_union_of_disjoint hz,
      card_union_of_disjoint J.separate,card_union_of_disjoint J.split]
    omega
  rw [hc] at hj
  have he := J.with_collective h H hd
  rw [card_union_of_disjoint hz] at he
  refine ⟨_,_,.mixed _ _ _ _ _ hg,Rat.cast_le.mpr ?_,le_rfl⟩
  linarith only [hj,he]

end
end Tuza.ColorPlan

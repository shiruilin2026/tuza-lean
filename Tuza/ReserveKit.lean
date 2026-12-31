import Tuza.ReserveSplit
import Tuza.RegularBlocks
import Tuza.Growth

/-! # Reserve blocks incident to a demand -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {i j : C.B}
    {e f r s : Sym2 V} {a b u v w t : V} {S : Finset V}
    (K : C.BlockKit) (h : IsFeasible (triangles G) F)

def MarkAt (C : ColorPlan G F) (e r : Sym2 V) : Prop :=
  r ∈ C.marks ∧ ∃ f ∈ C.blue, {e,f,r} ∈ triangles G

def MarkBase (C : ColorPlan G F) (e r : Sym2 V) : Prop :=
  r ∈ C.marks ∧ ∃ f ∈ C.blue, f ∈ bases (F \ C.B) ∧ {e,f,r} ∈ triangles G

def FreeReserve (C : ColorPlan G F) (e : Sym2 V) (i : C.B) : Prop :=
  C.MarkedReserve e i.val ∧ blockInputs G (F \ C.B) i.val = ∅

/-- Repeated copies of the same marked edge or reserve block do not
matter for this estimate. -/
structure FewMarks (C : ColorPlan G F) (e : Sym2 V) : Prop where
  q : ∀ r s, C.MarkBase e r → C.MarkBase e s → r = s
  reserves : ∀ i j, C.FreeReserve e i → C.FreeReserve e j → i = j

theorem MarkAt.block (H : C.MarkAt e r) : ∃ i : C.B, r ∈ C.zone i.val := by
  obtain ⟨i,hi,hr⟩ := C.inBlock _ H.1
  exact ⟨⟨i,hi⟩,by simpa [zone,hi] using hr⟩

theorem MarkAt.dichotomy (H : C.MarkAt e r) (hi : r ∈ C.zone i.val)
    (hn : blockInputs G (F \ C.B) i.val = ∅) :
    C.MarkBase e r ∨ C.FreeReserve e i := by
  obtain ⟨hr,f,hf,ht⟩ := H
  by_cases hb : f ∈ bases (F \ C.B)
  · exact .inl ⟨hr,f,hf,hb,ht⟩
  exact .inr ⟨⟨i.property,f,mem_sdiff.mpr ⟨(mem_sdiff.mp hf).1,hb⟩,r,hi,.inr hr,ht⟩,hn⟩

theorem MarkAt.shape (H : C.MarkAt s(a,b) r) :
    ∃ w v, (w = a ∨ w = b) ∧ v ≠ a ∧ v ≠ b ∧ r = s(w,v) ∧
      (s(a,v) ∈ C.blue ∨ s(a,v) = r) ∧ (s(b,v) ∈ C.blue ∨ s(b,v) = r) := by
  obtain ⟨_,f,hf,ht⟩ := H
  obtain ⟨x,y,v,he,rfl,rfl,ht'⟩ := named_contact ht rfl
  obtain ⟨_,hyv,hvx⟩ := tri_distinct (ht' ▸ ht : tri x y v ∈ triangles G)
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,v,.inr rfl,hvx,hyv.symm,rfl,.inl hf,.inr rfl⟩
  exact ⟨_,v,.inl rfl,hyv.symm,hvx,rfl,.inr rfl,.inl hf⟩

namespace BlockKit
include h
theorem complete (i : C.B) : (K.block i).Complete G := by
  let B := K.block i
  have act : ∀ e ∈ B.edges, e ∈ G.edgeSet := by
    intro d hd
    rw [show B.edges = _ from K.edges i] at hd
    exact C.zone_edge h (mem_filter.mp (C.sub i.property)).1 hd
  have ne {x y} (he : s(x,y) ∈ B.edges) : x ≠ y := (show G.Adj x y from act _ he).ne
  have huv := ne (show s(B.u,B.v) ∈ B.edges by simp [Block.edges])
  have huw := ne (show s(B.u,B.w) ∈ B.edges by simp [Block.edges])
  have huz := ne (show s(B.u,B.z) ∈ B.edges by simp [Block.edges])
  have hvw := ne (show s(B.v,B.w) ∈ B.edges by simp [Block.edges])
  have hvz := ne (show s(B.v,B.z) ∈ B.edges by simp [Block.edges])
  have hwz := ne (show s(B.w,B.z) ∈ B.edges by simp [Block.edges])
  refine ⟨?_,act⟩
  change B.points.card = _
  simp [Block.points,huv,huw,huz,hvw,hvz,hwz]

theorem on_block (i : C.B) : s(a,b) ∈ C.zone i.val ↔
    a ∈ (K.block i).points ∧ b ∈ (K.block i).points ∧ a ≠ b := by
  rw [← K.edges]
  exact (K.complete h i).iff_edge

theorem blue_out (i : C.B) (hf : f ∈ C.blue) : f ∉ C.zone i.val := by
  rw [zone,ite_eq_left i.property]
  exact disjoint_left.mp (C.block_disjoint_ordinary h i.property) (mem_sdiff.mp hf).1

theorem paid_input {c : V → Bool} (σ : C.B → Fin 3)
    (hi : r ∈ C.zone i.val) (hc : Cut.same c r = true)
    (hn : blockInputs G (F \ C.B) i.val ≠ ∅) : r ∈ K.buy false σ c :=
  K.paid σ i hi (C.zone_edge h (mem_filter.mp (C.sub i.property)).1 hi) hc
    (.inr (.inl (nonempty_iff_ne_empty.mpr hn)))

end BlockKit
end
end Tuza.ColorPlan

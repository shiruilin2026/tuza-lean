import Tuza.Joint18Bridge

/-! # The short demand of a D′ rule has a unique basic contact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
variable {e f p : Sym2 V} {S T W U : Edges V} (h : IsOptimal (triangles G) F)
    (A : C.PrimeRule S T W e f p)

include A h

theorem PrimeRule.short_only (hne : f ≠ e) (hu : U ∈ C.basicTriangles f) : U = T := by
  obtain ⟨ht,g,hg,r,hr,rfl⟩ := C.mem_basicTriangles.mp hu
  have hb := C.single_edge_blue h.feasible A.single A.short
  have hp := C.nonbase_blue hg
  have hk : C.Tag r r := .inl ⟨hr,rfl⟩
  obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp (mem_sdiff.mp hg).1
  have hn : {S} ≠ i := by
    rintro rfl
    rw [support_singleton] at hgi
    exact C.tagged_partner_out h.feasible A.single A.short ht hk hgi
  have hc : C.Contact {f,g,r} := ⟨r,by simp,.inl hr,f,hb,g,hp,rfl,_,C.single_ordinary A.single,
    _,hi,hn,by simpa using A.short,hgi⟩
  have H : C.Incidence S {f,g,r} f r := ⟨ht,hc,A.short,hb,g,hp,r,.inl hr,hk,rfl⟩
  rcases (A.complete H).resolve_left hne with he|he
  · exact he
  obtain ⟨a,_,hw,_⟩ := A.light
  obtain ⟨hw,_⟩ := mem_exteriorBases.mp hw
  obtain ⟨_,b,d,_,B,_,hw⟩ := C.mem_baseTriangles.mp hw
  have hm : b ∈ ({f,g,r} : Edges V) := by rw [he,hw]; simp
  have ho := (mem_sdiff.mp (B.blue h.feasible)).1
  obtain ⟨j,hj,hb',_⟩ := B
  have hx : b ∈ bases (F \ C.B) := mem_biUnion.mpr ⟨_,C.ordinary hj,hb'⟩
  simp only [mem_insert,mem_singleton] at hm
  exfalso
  rcases hm with rfl|rfl|rfl
  · exact (mem_sdiff.mp (C.single_nonbase h.feasible A.single A.short)).2 hx
  · exact (mem_sdiff.mp hg).2 hx
  exact hr (mem_union_left _ (in_old_support ho))

theorem PrimeRule.short_length (hne : f ≠ e) : (C.basicTriangles f).card ≤ 1 := by
  exact card_le_one.mpr fun _ hu _ hv =>
    (A.short_only h hne hu).trans (A.short_only h hne hv).symm

end
end Tuza.ColorPlan


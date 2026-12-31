import Tuza.FairNormalization

/-!
# Edges left after removing selected edges of singles

Outside the retained core an edge is removed, belongs to a tagged
class, or is an ordinary spoke. A triangle on a single that uses
two edges of the same book certifies a closing of that book.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {E S : Finset (Sym2 V)}
    {b : PageGroup (Sym2 V)} {x e f g : Sym2 V}

namespace ColorPlan
variable (C : ColorPlan G F)

/-- Every edge outside the ordinary support is tagged. This includes
unmarked inputs in blocks, as well as edges outside the extended support. -/
theorem tag_of_unoccupied (hx : x ∉ occupied (F \ C.B)) : ∃ k, C.Tag x k := by
  by_cases ho : x ∈ occupied F
  · obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp ho
    have hB : b ∈ C.B := by
      by_contra hn
      exact hx (support_subset_occupied (mem_sdiff.mpr ⟨hb,hn⟩) hxb)
    exact ⟨C.extra b,.inr ⟨b,hB,rfl,mem_insert_of_mem hxb⟩⟩
  by_cases he : x ∈ extended G F
  · have hm : x ∈ C.B.image C.extra := by
      rw [C.covers]
      exact mem_sdiff.mpr ⟨(mem_union.mp he).resolve_left ho,ho⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    exact ⟨C.extra b,.inr ⟨b,hb,rfl,mem_insert_self _ _⟩⟩
  exact ⟨x,.inl ⟨he,rfl⟩⟩

/-- The classification holds for arbitrary removed sets, without a
hypothesis that the removed edges can be omitted simultaneously. -/
theorem remainder_edge (h : IsFeasible (triangles G) F) (hx : x ∉ core F \ E) :
    x ∈ E ∨ (∃ k, C.Tag x k) ∨
      ∃ b ∈ books (F \ C.B), x ∈ support b ∧ x ∉ core (F \ C.B) := by
  by_cases he : x ∈ E
  · exact .inl he
  right
  by_cases ho : x ∈ occupied (F \ C.B)
  · have hnc : x ∉ core (F \ C.B) := by
      intro hc
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hc
      exact hx (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,(mem_sdiff.mp hb).1,hxb⟩,he⟩)
    obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp ho
    have hbook : b.card = 2 := by
      rcases h.valid _ (mem_sdiff.mp hb).1 with ⟨t,_,rfl⟩|⟨t,_,u,_,hne,_,rfl⟩
      · exact False.elim (hnc (mem_biUnion.mpr ⟨_,hb,by simpa using hxb⟩))
      · exact card_pair hne
    exact .inr ⟨b,mem_filter.mpr ⟨hb,hbook⟩,hxb,hnc⟩
  exact .inl (C.tag_of_unoccupied ho)

end ColorPlan

/-- If a triangle contains an edge of a single and two supported
edges of one book, the single edge closes that book. -/
theorem IsFeasible.same_book_closing (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (he : e ∈ S) (hb : b ∈ books F)
    (hf : f ∈ support b) (hg : g ∈ support b) (ht : {e,f,g} ∈ triangles G) :
    e ∈ closings G b := by
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  have hn : {S} ≠ b := by rintro rfl; simp at hc
  have hout : e ∉ support b := disjoint_left.mp (h.disjoint hs hb hn) (by simpa using he)
  have hfg : f ≠ g := by
    rintro rfl
    have h3 := triangles_triple G _ ht
    rw [insert_eq_of_mem (mem_singleton_self f)] at h3
    have h2 : ({e,f} : Finset (Sym2 V)).card ≤ 2 := card_le_two
    omega
  have htwo : 2 ≤ (({e,f,g} : Finset (Sym2 V)) ∩ support b).card := by
    rw [← card_pair hfg]
    exact card_le_card (subset_inter (subset_insert _ _)
      (insert_subset hf (singleton_subset_iff.mpr hg)))
  have het : e ∈ ({e,f,g} : Finset (Sym2 V)) := mem_insert_self _ _
  exact mem_closings.mpr
    ⟨triangle_subset_edges G ht het,hout,fun _ hx => endpoints_of_two ht htwo het hx⟩

end Tuza

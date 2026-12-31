import Tuza.DistinctBranches

/-!
# Inputs of base contacts on one demand (§4.1)

A common input vertex would give two source spokes forming a triangle
with one of the red edges. The two-book exclusion already handles the
necessary reorientation when the red edge lies in a block.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T U : Finset (Sym2 V)} {e f g r s d a k l : Sym2 V} {b : PageGroup (Sym2 V)}

/-- Two edges determine their triangle. -/
theorem contact_partner_ne (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hne : T ≠ U) (hT : T = {e,f,r}) (hU : U = {e,g,s}) : f ≠ g := by
  rintro rfl
  obtain ⟨x,y,z,rfl,rfl,rfl,hform⟩ := named_contact ht hT
  have hxy : s(x, y) ∈ U := by simp [hU]
  have hxz : s(x, z) ∈ U := by simp [hU]
  have hyz := (tri_distinct (show tri x y z ∈ triangles G by rwa [← hform])).2.1
  have hmem := triangle_ends hu hxy hxz (by simp) (by simp) hyz
  apply hne
  refine eq_of_subset_of_card_le ?_ (by rw [triangles_triple G _ ht,triangles_triple G _ hu])
  rw [hT]
  exact insert_subset hxy (insert_subset hxz (singleton_subset_iff.mpr hmem))

namespace ColorPlan

/-- Every edge of a released ordinary book is blue. -/
theorem released_blue (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (hb : b ∈ C.release) (he : e ∈ support b) : e ∈ C.blue := by
  have hbO := (mem_filter.mp (C.ordinary hb)).1
  refine mem_sdiff.mpr ⟨support_subset_occupied hbO he,?_⟩
  intro hm
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hm
  obtain ⟨hjB,hjn⟩ := mem_sdiff.mp hj
  have hjO := (mem_filter.mp hjB).1
  have heq := h.owner (mem_sdiff.mp hbO).1 (mem_sdiff.mp hjO).1 he (fixed_subset _ hej)
  exact hjn (heq ▸ hb)

/-- If two inputs meet, every graph edge linking the two bases is in
the ordinary support. Otherwise the two spokes give a forbidden contact. -/
theorem Calls.link_occupied (hf : C.Calls f d) (hg : C.Calls g a)
    (h : IsOptimal (triangles G) F) (hne : d ≠ a)
    {x y z : V} (hx : x ∈ f) (hy : y ∈ g) (hz : z ∈ d) (hz' : z ∈ a)
    (hxy : s(x, y) ∈ G.edgeSet) : s(x, y) ∈ occupied (F \ C.B) := by
  obtain ⟨i,hi,hfi,hdi⟩ := hf
  obtain ⟨j,hj,hgj,haj⟩ := hg
  obtain ⟨hiO,hic⟩ := mem_filter.mp (C.ordinary hi)
  obtain ⟨hjO,hjc⟩ := mem_filter.mp (C.ordinary hj)
  have hiF := (mem_sdiff.mp hiO).1
  have hjF := (mem_sdiff.mp hjO).1
  have hvi := h.feasible.valid i hiF
  have hvj := h.feasible.valid j hjF
  have hij : i ≠ j := by
    rintro rfl
    exact hne (card_le_one.mp (hvi.closings_card hic) _ hdi _ haj)
  have hxz := (hvi.base_to_tip hic hfi hdi hx hz).2
  have hzy : s(z, y) ∈ support j := by
    rw [Sym2.eq_swap]
    exact (hvj.base_to_tip hjc hgj haj hy hz').2
  have ht : tri x z y ∈ triangles G :=
    triangle_mem G (h.feasible.support_edge hiF hxz) (h.feasible.support_edge hjF hzy)
      (show G.Adj x y from hxy).symm
  by_contra hnot
  exact C.no_two_books h ht (tri_edges _ _ _) hnot
    (C.released_blue h.feasible hi hxz) (C.released_blue h.feasible hj hzy)
    (C.ordinary hi) (C.ordinary hj) hij hxz hzy

/-- The inputs on a common demand are vertex-disjoint. Only the second
off-base edge needs to be red, and the two classes can be arbitrary. -/
theorem same_edge_inputs (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hne : T ≠ U) (hT : T = {e,f,r}) (hU : U = {e,g,s})
    (hf : C.Calls f d) (hg : C.Calls g a) (hs : C.Red s) : Apart d a := by
  have hfg := contact_partner_ne ht hu hne hT hU
  have hda : d ≠ a := fun heq =>
    hfg (hf.same_input (show C.Calls g d by rw [heq]; exact hg) h.feasible hinj)
  by_contra hn
  have hb := hf.bases_apart hg h.feasible hda hn
  unfold Apart at hn
  push Not at hn
  obtain ⟨c,hcd,hca⟩ := hn
  obtain ⟨x,y,z,rfl,rfl,rfl,hform⟩ := named_contact hu hU
  obtain ⟨w,hw,hwf⟩ := common_vertex_in_triangle ht
    (by simp [hT] : s(x, y) ∈ T) (by simp [hT] : f ∈ T)
  have hwy := (Sym2.mem_iff.mp hw).resolve_left (fun heq => hb w hwf (by simp [heq]))
  have hyf : y ∈ f := hwy ▸ hwf
  have hyz := triangle_subset_edges G hu (by simp [hU] : s(y, z) ∈ U)
  exact C.red_out h.feasible hs
    (hf.link_occupied hg h hda hyf (by simp : z ∈ s(x, z)) hcd hca hyz)

/-- Distinct red keys already imply distinct contacts on the demand. -/
theorem same_edge_inputs_of_tags (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,r}) (hU : U = {e,g,s})
    (hf : C.Calls f d) (hg : C.Calls g a) (hr : C.Red r) (hs : C.Red s)
    (hkr : C.Tag r k) (hls : C.Tag s l) (hkl : k ≠ l) : Apart d a := by
  refine C.same_edge_inputs h hinj ht hu ?_ hT hU hf hg hs
  intro heq
  have hmem : r ∈ U := by rw [← heq,hT]; simp
  rw [hU,mem_insert,mem_insert,mem_singleton] at hmem
  rcases hmem with hh | hh | hh
  · have hc := triangles_triple G _ ht
    rw [hT,hh,pair_comm f e,insert_idem] at hc
    have := card_le_two (a := e) (b := f)
    omega
  · obtain ⟨i,hi,hgi,_⟩ := hg
    exact C.red_out h.feasible hr (hh ▸
      support_subset_occupied (mem_filter.mp (C.ordinary hi)).1 (fixed_subset i hgi))
  · exact hkl (C.tag_unique h.feasible hkr (hh ▸ hls))

end ColorPlan
end Tuza

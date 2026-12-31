import Tuza.AdjacentRows

/-! # Excluding the two input vertices as the spoke-contact tip (§4.1) -/

namespace Tuza
open Finset Sym2 Adjacent

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {α β a u v c d : V}

/-- If the new tip were a page vertex, the second red edge would be an
occupied spoke or the two exposed edges would complete a triangle
whose only occupied edge is a spoke. -/
theorem IsOptimal.spoke_tip (h : IsOptimal (triangles G) F)
    (hg : pairBook β u c d ∈ books F)
    (hred : s(α,u) ∉ occupied F) (hredG : s(α,u) ∈ G.edgeSet)
    (hav : s(a,v) ∉ occupied F) (havG : s(a,v) ∈ G.edgeSet)
    (ha : a = α ∨ a = β) : v ≠ c ∧ v ≠ d := by
  have hcd := (corners h.feasible hg).2.2.2.2.2
  have hgf := (mem_filter.mp hg).1
  suffices hn : ¬ (v = c ∨ v = d) from not_or.mp hn
  intro hv
  have hp : tri β u v ∈ pairBook β u c d := by
    rcases hv with rfl|rfl <;> simp [pairBook]
  have hs := Subset.trans (subset_support hp) (support_subset_occupied hgf)
  rcases ha with rfl|rfl
  case inr => exact hav (hs (tip_edge _ _ _))
  have huv : s(u,v) ∈ support (pairBook β u c d) := subset_support hp (by simp [tri])
  have ht := triangle_mem G hredG (h.feasible.support_edge hgf huv)
    (show G.Adj a v from havG).symm
  have hsing : tri a u v ∩ occupied F = {s(u,v)} := by
    refine eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨by simp [tri],support_subset_occupied hgf huv⟩,?_⟩
    intro e he
    obtain ⟨he,ho⟩ := mem_inter.mp he
    rw [tri_edges,mem_insert,mem_insert,mem_singleton] at he
    exact ((he.resolve_left (ne_of_mem_of_not_mem ho hred)).resolve_right
      (ne_of_mem_of_not_mem ho hav))
  obtain ⟨p,q,hb,_,heq⟩ := h.only_base (triangles_triple G) ht hsing
  have hc : s(u,v) ∈ core F :=
    mem_biUnion.mpr ⟨_,hb,by rw [fixed_pair,heq]; simp⟩
  rcases hv with rfl|rfl
  · exact (h.feasible.spoke_not_core hgf hcd).2 hc
  · have hs' : {tri β u v,tri β u c} ∈ F := by rw [pair_comm]; exact hgf
    exact (h.feasible.spoke_not_core hs' hcd.symm).2 hc

end Tuza

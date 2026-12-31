import Tuza.StripPair
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # Removing the triangles meeting a prescribed packing -/
namespace Tuza
open Finset Sym2 FullCut

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {P : PageGroup (Sym2 V)} {D U : Edges V}

/-- Deleting edges preserves exactly the triangles avoiding the deleted set. -/
theorem triangle_deleteEdges_iff :
    U ∈ triangles (G.deleteEdges D) ↔ U ∈ triangles G ∧ Disjoint U D := by
  constructor
  · intro hu
    refine ⟨?_,disjoint_left.mpr fun e he => ?_⟩
    · obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles _).mp hu
      exact triangle_mem G (G.deleteEdges_le D hab) (G.deleteEdges_le D hbc)
        (G.deleteEdges_le D hca)
    have he' := triangle_subset_edges _ hu he
    rw [SimpleGraph.edgeSet_deleteEdges] at he'
    exact he'.2
  rintro ⟨hu,hd⟩
  obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles G).mp hu
  apply triangle_mem
  · exact SimpleGraph.deleteEdges_adj.mpr ⟨hab,disjoint_left.mp hd (by simp [tri])⟩
  · exact SimpleGraph.deleteEdges_adj.mpr ⟨hbc,disjoint_left.mp hd (by simp [tri])⟩
  · exact SimpleGraph.deleteEdges_adj.mpr ⟨hca,disjoint_left.mp hd (by simp [tri])⟩

/-- Any surviving packing extends by all of `P`, and adding `D` lifts a
cover of the remaining graph to a cover of the original graph. -/
theorem strip_packing (hp : IsPacking (triangles G) P)
    (his : ∀ U ∈ triangles G, Disjoint U D → ∀ T ∈ P, Disjoint T U) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧
      packingNumber H + P.card ≤ packingNumber G ∧
      coveringNumber G ≤ coveringNumber H + D.card := by
  let H := G.deleteEdges D
  have hs : triangles H ⊆ triangles G := fun _ hu => (triangle_deleteEdges_iff.mp hu).1
  refine ⟨H,hs,?_,?_⟩
  · obtain ⟨Q,hq,hsize⟩ := exists_packing (triangles H)
    have hQ : IsPacking (triangles G) Q := ⟨hq.1.trans hs,hq.2⟩
    have hd : Disjoint (Q.biUnion id) (P.biUnion id) := by
      refine (disjoint_biUnion_left _ _ _).mpr fun U hu => ?_
      obtain ⟨hU,hUD⟩ := triangle_deleteEdges_iff.mp (hq.1 hu)
      exact (disjoint_biUnion_right _ _ _).mpr fun T ht => (his U hU hUD T ht).symm
    obtain ⟨h,c⟩ := hQ.paste hp (triangles_triple G) hd
    have hle := h.card_le
    rw [c,hsize] at hle
    exact hle
  obtain ⟨C,hc,hsize⟩ := (triangles_triple H).exists_cover
  have hC : IsCover (triangles G) (C ∪ D) := by
    intro U hu
    by_cases hd : Disjoint U D
    · obtain ⟨e,he,heC⟩ := hc U (triangle_deleteEdges_iff.mpr ⟨hu,hd⟩)
      exact ⟨e,he,mem_union_left _ heC⟩
    obtain ⟨e,he,heD⟩ := not_disjoint_iff.mp hd
    exact ⟨e,he,mem_union_right _ heD⟩
  exact hC.tau_le.trans ((card_union_le _ _).trans (Nat.add_le_add hsize.le le_rfl))

/-- In a counterexample minimal by packing number, covering all triangles
meeting a nonempty packing costs strictly more than 49/20 per member. -/
theorem critical_packing (h : 49 * packingNumber G < 20 * coveringNumber G)
    (hmin : ∀ H : SimpleGraph V, triangles H ⊆ triangles G →
      packingNumber H < packingNumber G → 20 * coveringNumber H ≤ 49 * packingNumber H)
    (hp : IsPacking (triangles G) P) (hne : P.Nonempty)
    (his : ∀ U ∈ triangles G, Disjoint U D → ∀ T ∈ P, Disjoint T U) :
    49 * P.card < 20 * D.card := by
  obtain ⟨H,hs,hp',hc⟩ := strip_packing hp his
  have hpos := card_pos.mpr hne
  have hb := hmin H hs (by omega)
  omega

end Tuza

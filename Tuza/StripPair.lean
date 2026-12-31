import Tuza.FourStrongBound

/-! # Removing triangles hit by two specific edges -/
namespace Tuza
open Finset Sym2 FullCut Components

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {T : Edges V} {f d : Sym2 V}

/-- Restricting to the support of the remaining triangles does not create
any new triangle or lose a surviving one. -/
theorem strip_pair_triangles (G : SimpleGraph V) (f d : Sym2 V) :
    triangles (graphOf ((triangles G).filter fun U => f ∉ U ∧ d ∉ U)) =
      (triangles G).filter fun U => f ∉ U ∧ d ∉ U := by
  let R := (triangles G).filter fun U => f ∉ U ∧ d ∉ U
  have hsub : graphOf R ≤ G := by
    apply (SimpleGraph.fromEdgeSet_le _).mpr
    intro e he
    obtain ⟨t,ht,het⟩ := mem_biUnion.mp he.1
    exact triangle_subset_edges G (mem_filter.mp ht).1 het
  change triangles (graphOf R) = R
  ext U
  constructor
  · intro hU
    have avoid {e} (he : ∀ t ∈ R, e ∉ t) : e ∉ U := by
      intro heU
      have he' := triangle_subset_edges (graphOf R) hU heU
      rw [graphOf,SimpleGraph.edgeSet_fromEdgeSet] at he'
      have hes : e ∈ support R := he'.1
      obtain ⟨t,ht,het⟩ := mem_biUnion.mp hes
      exact he t ht het
    refine mem_filter.mpr ⟨?_,avoid (fun _ ht => (mem_filter.mp ht).2.1),
      avoid (fun _ ht => (mem_filter.mp ht).2.2)⟩
    obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles _).mp hU
    exact triangle_mem G (hsub hab) (hsub hbc) (hsub hca)
  · intro hU
    obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles G).mp (mem_filter.mp hU).1
    apply triangle_mem
    · exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨subset_support hU (by simp [tri]),hab.ne⟩
    · exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨subset_support hU (by simp [tri]),hbc.ne⟩
    · exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨subset_support hU (by simp [tri]),hca.ne⟩

theorem strip_pair (ht : T ∈ triangles G)
    (his : ∀ U ∈ triangles G, f ∉ U → d ∉ U → Disjoint T U) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧
      packingNumber H + 1 ≤ packingNumber G ∧ coveringNumber G ≤ coveringNumber H + 2 := by
  let H := graphOf ((triangles G).filter fun U => f ∉ U ∧ d ∉ U)
  have hH : triangles H = (triangles G).filter fun U => f ∉ U ∧ d ∉ U :=
    strip_pair_triangles G f d
  have hsub : triangles H ⊆ triangles G := hH ▸ filter_subset _ _
  refine ⟨H,hsub,?_,?_⟩
  · obtain ⟨P,hp,hc⟩ := exists_packing (triangles H)
    have hP : IsPacking (triangles G) P := ⟨hp.1.trans hsub,hp.2⟩
    have hd (U) (hu : U ∈ P) : Disjoint T U := by
      obtain ⟨hU,hf,hd⟩ := mem_filter.mp (hH ▸ hp.1 hu :
        U ∈ (triangles G).filter fun W => f ∉ W ∧ d ∉ W)
      exact his U hU hf hd
    have hn : T ∉ P := by
      intro h
      obtain ⟨e,he⟩ := (triangles_triple G).ne ht
      exact disjoint_left.mp (hd T h) he he
    have hp' := (hP.insert ht hd).card_le
    rw [card_insert_of_notMem hn,hc] at hp'
    exact hp'
  obtain ⟨C,hc,hsize⟩ := (triangles_triple H).exists_cover
  have hC : IsCover (triangles G) (C ∪ {f,d}) := by
    intro U hu
    by_cases hf : f ∈ U
    · exact ⟨f,hf,by simp⟩
    by_cases hd : d ∈ U
    · exact ⟨d,hd,by simp⟩
    obtain ⟨e,he,hc'⟩ := hc U (by rw [hH]; exact mem_filter.mpr ⟨hu,hf,hd⟩)
    exact ⟨e,he,mem_union_left _ hc'⟩
  exact hC.tau_le.trans ((card_union_le _ _).trans (Nat.add_le_add hsize.le card_le_two))

end Tuza

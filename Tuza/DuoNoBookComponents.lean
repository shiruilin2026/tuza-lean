import Tuza.DuoNoBookRoot

/-! # The component saving and the four-clique-free specialization -/
namespace Tuza
open Finset Sym2 Components
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B F : GroupFamily (Sym2 V)}

theorem ExtendedBook.mono {H : SimpleGraph V} {f d : Sym2 V}
    (h : ExtendedBook H f d) (hsub : H ≤ G) : ExtendedBook G f d := by
  have ht : triangles H ⊆ triangles G := by
    intro T hT
    obtain ⟨x,y,z,ha,hb,hc,rfl⟩ := (mem_triangles H).mp hT
    exact triangle_mem G (hsub ha) (hsub hb) (hsub hc)
  obtain ⟨g,hg,hc,hf,hd,⟨T,hT,hfT,hn⟩,U,hU,hdU,hu⟩ := h
  refine ⟨g,?_,hc,hf,?_,⟨T,ht hT,hfT,hn⟩,U,ht hU,hdU,hu⟩
  · rcases hg with ⟨t,h₁,h₂⟩|⟨t,h₁,u,h₂,h₃⟩
    · exact .inl ⟨t,ht h₁,h₂⟩
    exact .inr ⟨t,ht h₁,u,ht h₂,h₃⟩
  obtain ⟨he,hrest⟩ := mem_closings.mp hd
  exact mem_closings.mpr ⟨SimpleGraph.edgeSet_mono hsub he,hrest⟩

/-- Each edge-sharing component earns an integer unit in the strict inequality. -/
theorem no_book_components (hn : ∀ f d, ¬ExtendedBook G f d) :
    20 * coveringNumber G + 16 * deficit (triangles G) + kappa G ≤
      49 * packingNumber G := by
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  rw [deficit_eq hF]
  apply component_saving hF
  intro J hj
  have hsub : graphOf J ≤ G := by
    apply (SimpleGraph.fromEdgeSet_le _).mpr
    intro e he
    obtain ⟨t,ht,het⟩ := mem_biUnion.mp he.1
    exact triangle_subset_edges G ((decomposition (triangles G)).subset hj ht) het
  have hp : 0 < packingNumber (graphOf J) := by
    obtain ⟨t,ht⟩ := (decomposition (triangles G)).nonempty J hj
    have hpack : IsPacking J {t} := by simp [IsPacking,ht]
    rw [packingNumber,component_triangles hj]
    exact (show 1 ≤ nu J by simpa using hpack.card_le)
  have h := no_book_strict (fun f d he => hn f d (he.mono hsub)) hp
  simpa [coveringNumber,packingNumber,component_triangles hj] using h

theorem cliqueFree_no_extended_book (hk : G.CliqueFree 4) :
    ∀ f d, ¬ExtendedBook G f d := by
  rintro f d ⟨g,hg,hc,_,hd,_⟩
  obtain ⟨K,hK,hall⟩ := hg.completed hc hd
  exact hk K ⟨fun x hx y hy hxy => hg.block_edge hd (hall x hx y hy hxy),hK⟩

/-- In a four-clique-free graph normalization does not require any blocks. -/
theorem IsOptimal.cliqueFree_normal (h : IsOptimal (triangles G) F) (hk : G.CliqueFree 4) :
    NormalBlocks G F ∅ := by
  refine ⟨by simpa using h,by simp [books],by simp,by simp,?_,by simp,?_,by simp⟩
  · simp
  simp [extended,h.feasible.cliqueFree_supplement hk]

/-- Unlike the general support-radius statement, this holds for every optimal family. -/
theorem IsOptimal.cliqueFree_combined (h : IsOptimal (triangles G) F) (hk : G.CliqueFree 4) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) := by
  simpa using (h.cliqueFree_normal hk).no_book_combined (cliqueFree_no_extended_book hk)

theorem cliqueFree_root (hk : G.CliqueFree 4) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) :=
  no_book_root (cliqueFree_no_extended_book hk)

theorem IsOptimal.cliqueFree_spread (h : IsOptimal (triangles G) F) (hk : G.CliqueFree 4) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G F := by
  have hc := h.cliqueFree_combined hk
  rw [← max_add_add_left] at hc
  linarith only [(max_le_iff.mp hc).2]

theorem cliqueFree_degree [DecidableRel G.Adj] (hk : G.CliqueFree 4) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 11 / (80 * G.maxDegree)) * packingNumber G :=
  no_book_degree (cliqueFree_no_extended_book hk)

theorem cliqueFree_components (hk : G.CliqueFree 4) :
    20 * coveringNumber G + 16 * deficit (triangles G) + kappa G ≤
      49 * packingNumber G :=
  no_book_components (cliqueFree_no_extended_book hk)

end
end Tuza

import Tuza.ClaimClique

/-! # An isolatable triangle or a four-cycle with many incident triangles -/
namespace Tuza
open Sym2 Finset FullCut
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {a b c d : V}

/-- At least three distinct triangles contain this edge. -/
def SquareHeavy (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  3 ≤ ((triangles G).filter fun T => e ∈ T).card

/-- A four-clique, ordered so that the cycle `a,c,b,d,a` has heavy edges. -/
def ThickSquare (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, tri a b c ∈ triangles G ∧ tri a b d ∈ triangles G ∧
    tri c d a ∈ triangles G ∧ tri c d b ∈ triangles G ∧
    SquareHeavy G s(a,c) ∧ SquareHeavy G s(a,d) ∧
    SquareHeavy G s(b,c) ∧ SquareHeavy G s(b,d)

theorem thickSquare_mono (hs : triangles H ⊆ triangles G) (h : ThickSquare H) :
    ThickSquare G := by
  have mono (e : Sym2 V) (he : SquareHeavy H e) : SquareHeavy G e :=
    le_trans he (card_le_card (filter_subset_filter _ hs))
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,hac,had,hbc,hbd⟩ := h
  exact ⟨a,b,c,d,hs h₁,hs h₂,hs h₃,hs h₄,mono _ hac,mono _ had,mono _ hbc,mono _ hbd⟩

private theorem square_heavy_of_extra (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    {U : Edges V} (hu : U ∈ triangles G) (he : s(a,b) ∈ U)
    (hr : s(b,c) ∉ U) (hs : s(a,d) ∉ U) : SquareHeavy G s(a,b) := by
  have ht := triangle_mem G hab hbc hac.symm
  have hv := triangle_mem G hab hbd had.symm
  exact two_lt_card_iff.mpr ⟨tri a b c,tri a b d,U,
    mem_filter.mpr ⟨ht,by simp [tri]⟩,mem_filter.mpr ⟨hv,by simp [tri]⟩,
    mem_filter.mpr ⟨hu,he⟩,fun h => hcd.ne (tri_tip_inj ht h),
    fun h => hr (h ▸ (by simp [tri] : s(b,c) ∈ tri a b c)),
    fun h => hs (h ▸ (by simp [tri,Sym2.eq_swap] : s(a,d) ∈ tri a b d))⟩

private def SquareIsolation (G : SimpleGraph V) : Prop :=
  ∃ (T : Edges V) (r s : Sym2 V), T ∈ triangles G ∧
    ∀ U ∈ triangles G, r ∉ U → s ∉ U → Disjoint T U

private theorem square_neighbor (hn : ¬ SquareIsolation G)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (hl : ¬ SquareHeavy G s(a,b)) : SquareHeavy G s(a,c) := by
  by_contra hl'
  apply hn
  refine ⟨tri a b c,s(b,c),s(a,d),triangle_mem G hab hbc hac.symm,?_⟩
  intro U hu hr hs
  apply disjoint_left.mpr
  intro e he he'
  simp only [tri,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hl (square_heavy_of_extra hab hac had hbc hbd hcd hu he' hr hs)
  · exact hr he'
  · rw [Sym2.eq_swap] at he' hr
    exact hl' (square_heavy_of_extra hac hab had hbc.symm hcd hbd hu he' hr hs)

private theorem square_of_light (hn : ¬ SquareIsolation G)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (hl : ¬ SquareHeavy G s(a,b)) : ThickSquare G := by
  have hl' : ¬ SquareHeavy G s(b,a) := by rwa [Sym2.eq_swap]
  exact ⟨a,b,c,d,triangle_mem G hab hbc hac.symm,triangle_mem G hab hbd had.symm,
    triangle_mem G hcd had.symm hac,triangle_mem G hcd hbd.symm hbc,
    square_neighbor hn hab hac had hbc hbd hcd hl,
    square_neighbor hn hab had hac hbd hbc hcd.symm hl,
    square_neighbor hn hab.symm hbc hbd hac had hcd hl',
    square_neighbor hn hab.symm hbd hbc had hac hcd.symm hl'⟩

theorem isolate_or_thick {f d : Sym2 V} (he : ExtendedBook G f d) :
    ThickSquare G ∨ ∃ (T : Edges V) (r s : Sym2 V), T ∈ triangles G ∧
      ∀ U ∈ triangles G, r ∉ U → s ∉ U → Disjoint T U := by
  apply or_iff_not_imp_right.mpr
  intro hn
  obtain ⟨g,hg,hsize,_,hd,_⟩ := he
  obtain ⟨a,b,c,z,rfl,rfl,ha,hb⟩ := hg.block_faces hsize hd
  have hc := hg.subset (by simp : tri a b c ∈ _)
  have hz := hg.subset (by simp : tri a b z ∈ _)
  have hab : G.Adj a b := triangle_subset_edges G hc (by simp [tri] : s(a,b) ∈ _)
  have hac : G.Adj a c := triangle_subset_edges G ha (by simp [tri] : s(a,c) ∈ _)
  have haz : G.Adj a z := triangle_subset_edges G hz (by simp [tri,Sym2.eq_swap] : s(a,z) ∈ _)
  have hbc : G.Adj b c := triangle_subset_edges G hc (by simp [tri] : s(b,c) ∈ _)
  have hbz : G.Adj b z := triangle_subset_edges G hz (by simp [tri] : s(b,z) ∈ _)
  have hcz : G.Adj c z := triangle_subset_edges G ha (by simp [tri] : s(c,z) ∈ _)
  by_cases h₁ : SquareHeavy G s(a,c)
  · by_cases h₂ : SquareHeavy G s(a,z)
    · by_cases h₃ : SquareHeavy G s(b,c)
      · by_cases h₄ : SquareHeavy G s(b,z)
        · exact ⟨a,b,c,z,hc,hz,ha,hb,h₁,h₂,h₃,h₄⟩
        · exact square_of_light hn hbz hab.symm hbc haz.symm hcz.symm hac h₄
      · exact square_of_light hn hbc hab.symm hbz hac.symm hcz haz h₃
    · exact square_of_light hn haz hab hac hbz.symm hcz.symm hbc h₂
  · exact square_of_light hn hac hab haz hbc.symm hcz hbz h₁

end Tuza

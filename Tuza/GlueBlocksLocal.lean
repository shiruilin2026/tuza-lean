import Tuza.Components
import Tuza.Normalize

/-! # Optimal unions and closing edges in a decomposition of the triangle family -/

namespace Tuza.Components
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : PageGroup E} {C : GroupFamily E}

theorem Decomposition.optimal_biUnion (d : Decomposition H C) (h : TripleSystem H)
    (W : PageGroup E → GroupFamily E) (hw : ∀ J ∈ C, IsOptimal J (W J)) :
    IsOptimal H (C.biUnion W) := by
  have aux (D : GroupFamily E) (hd : D ⊆ C) :
      IsOptimal (D.biUnion id) (D.biUnion W) := by
    induction D using Finset.induction_on with
    | empty =>
      obtain ⟨F,hF⟩ := exists_optimal (∅ : PageGroup E)
      have hf : F = ∅ := by
        refine eq_empty_of_forall_notMem fun g hg => ?_
        obtain ⟨t,ht⟩ := (hF.feasible.valid _ hg).nonempty
        exact notMem_empty t ((hF.feasible.valid _ hg).subset ht)
      simpa only [biUnion_empty, hf] using hF
    | @insert I D hi ih =>
      obtain ⟨hic,hd'⟩ := insert_subset_iff.mp hd
      have hdis : Disjoint (support I) (support (D.biUnion id)) := by
        refine disjoint_left.mpr fun e he he' => ?_
        obtain ⟨t,ht,het⟩ := mem_biUnion.mp he'
        obtain ⟨J,hj,ht⟩ := mem_biUnion.mp ht
        exact disjoint_left.mp (d.disjoint hic (hd' hj) (fun hh => hi (hh.symm ▸ hj)))
          he (subset_support ht het)
      rw [biUnion_insert,biUnion_insert,id_eq]
      exact optimal_union (d.triple h hic) hdis (hw I hic) (ih hd')
  rw [← d.union_eq]
  exact aux C (Subset.refl _)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D : GroupFamily (Sym2 V)} {I J g : PageGroup (Sym2 V)} {e : Sym2 V}
  (d : Decomposition (triangles G) D)

include d

theorem Decomposition.edge_owner (hi : I ∈ D) (hj : J ∈ D)
    (he : e ∈ support I) (he' : e ∈ support J) : I = J :=
  by_contra fun hn => disjoint_left.mp (d.disjoint hi hj hn) he he'

theorem Decomposition.group_support (hj : J ∈ D) (hv : ValidGroup (triangles (graphOf J)) g) :
    support g ⊆ support J := by
  rw [d.recover hj] at hv
  intro e he
  obtain ⟨T,ht,het⟩ := mem_biUnion.mp he
  exact subset_support (hv.subset ht) het

theorem Decomposition.closing_support (hj : J ∈ D) (hv : ValidGroup (triangles (graphOf J)) g)
    (hc : g.card = 2) : closings G g ⊆ support J := by
  obtain ⟨a,b,c,u,rfl,_,_⟩ := hv.shape hc
  rw [d.recover hj] at hv
  have ht := hv.subset (show tri a b c ∈ _ by simp)
  have hs := hv.subset (show tri a b u ∈ _ by simp)
  intro e he
  obtain rfl := mem_singleton.mp (closing_subset G a b c u he)
  have hbc : G.Adj b c := triangle_subset_edges G (d.subset hj ht) (by simp [tri] : s(b,c) ∈ _)
  have hbu : G.Adj b u := triangle_subset_edges G (d.subset hj hs) (by simp [tri] : s(b,u) ∈ _)
  have hcu : G.Adj c u := (mem_closings.mp he).1
  have hb := triangle_mem G hbc hcu hbu.symm
  have hu := d.closed hj ht (linked_of_meet (d.subset hj ht) hb
    (not_disjoint_iff.mpr ⟨s(b,c),by simp [tri],by simp [tri]⟩))
  exact subset_support hu (by simp [tri])

theorem Decomposition.closings_eq (hj : J ∈ D) (hv : ValidGroup (triangles (graphOf J)) g)
    (hc : g.card = 2) : closings G g = closings (graphOf J) g := by
  ext e
  induction e using Sym2.ind with | h x y =>
  constructor
  · intro he
    obtain ⟨hg,hn,ho⟩ := mem_closings.mp he
    have haj : (graphOf J).Adj x y := (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨d.closing_support hj hv hc he,(show G.Adj x y from hg).ne⟩
    exact mem_closings.mpr ⟨haj,hn,ho⟩
  intro he
  obtain ⟨hg,hn,ho⟩ := mem_closings.mp he
  have hh : s(x,y) ∈ support J := ((SimpleGraph.fromEdgeSet_adj _).mp hg).1
  obtain ⟨T,hT,heT⟩ := mem_biUnion.mp hh
  exact mem_closings.mpr ⟨triangle_subset_edges G (d.subset hj hT) heT,hn,ho⟩

theorem Decomposition.block_subset (hj : J ∈ D) (hv : ValidGroup (triangles (graphOf J)) g)
    (hc : g.card = 2) : blockSet G g ⊆ support J :=
  union_subset (d.closing_support hj hv hc) (d.group_support hj hv)

theorem Decomposition.block_eq (hj : J ∈ D) (hv : ValidGroup (triangles (graphOf J)) g)
    (hc : g.card = 2) : blockSet G g = blockSet (graphOf J) g := by
  rw [blockSet,blockSet,d.closings_eq hj hv hc]

end Tuza.Components

import Tuza.WeightBills

/-! # Combining the maximizing packings across triangle components -/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Edges V}

variable {J : PageGroup (Sym2 V)}

theorem component_isAnchor (hj : J ∈ parts (triangles G)) (ha : IsAnchor (graphOf J) S) :
    IsAnchor G S := by
  have d := decomposition (triangles G)
  have hs : triangles (graphOf J) ⊆ triangles G := by rw [d.recover hj]; exact d.subset hj
  obtain ⟨f,b,g,hg,hc,hf,hb,T,ht,hft,hn,U,hu,hbu,hd,hr,hrest⟩ := ha
  rw [← d.closings_eq hj hg hc] at hb
  refine ⟨f,b,g,?_,hc,hf,hb,T,hs ht,hft,hn,U,hs hu,hbu,hd,hs hr,hrest⟩
  rcases hg with ⟨t,ht',h⟩|⟨t,ht',u,hu',h⟩
  · exact .inl ⟨_,hs ht',h⟩
  exact .inr ⟨_,hs ht',_,hs hu',h⟩

theorem component_linked (hj : J ∈ parts (triangles G)) :
    linkedRegion (graphOf J) ⊆ linkedRegion G := by
  have d := decomposition (triangles G)
  have hs : triangles (graphOf J) ⊆ triangles G := by rw [d.recover hj]; exact d.subset hj
  intro S hS
  obtain ⟨ht,hm⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hs ht,hm.imp (component_isAnchor hj) ?_⟩
  rintro ⟨U,ha,hd,T,hu,hh⟩
  exact ⟨U,component_isAnchor hj ha,hd,T,hs hu,hh⟩

theorem component_weight (hj : J ∈ parts (triangles G)) (S : Edges V) :
    anchorCost (graphOf J) S ≤ anchorCost G S := by
  have d := decomposition (triangles G)
  have hs : triangles (graphOf J) ⊆ triangles G := by rw [d.recover hj]; exact d.subset hj
  unfold anchorCost
  apply Nat.add_le_add_left
  split
  · rename_i ha
    rw [ite_eq_left (show wideAnchor G S from ⟨component_isAnchor hj ha.1,
      ha.2.trans_le (card_le_card ?_)⟩)]
    intro v hv
    obtain ⟨hu,T,ht,he,hf⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hu,T,hs ht,he,hf⟩
  exact Nat.zero_le _

theorem packingWeight_sum (G : SimpleGraph V) :
    ∑ J ∈ parts (triangles G), packingWeight (graphOf J) ≤ packingWeight G := by
  have d := decomposition (triangles G)
  choose P hp he using fun I : PageGroup (Sym2 V) => weight_attained (graphOf I)
  have sub (I) (hi : I ∈ parts (triangles G)) : P I ⊆ I := by
    have hs : P I ⊆ triangles (graphOf I) := (hp I).1.trans (filter_subset _ _)
    rwa [d.recover hi] at hs
  have sep (I) (hi : I ∈ parts (triangles G)) (J) (hj : J ∈ parts (triangles G))
      (hne : I ≠ J) (T) (ht : T ∈ P I) (U) (hu : U ∈ P J) : Disjoint T U :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp (d.disjoint hi hj hne)
      (subset_support (sub I hi ht) hx) (subset_support (sub J hj hu) hy)
  have hd : Set.PairwiseDisjoint (↑(parts (triangles G))) P := by
    intro I hi J hj hne
    refine disjoint_left.mpr fun T ht hu => ?_
    have hem := disjoint_self.mp (sep I hi J hj hne T ht T hu)
    have hc := triangles_triple G T (d.subset hi (sub I hi ht))
    simp [hem] at hc
  have hpack : IsPacking (linkedRegion G) ((parts (triangles G)).biUnion P) := by
    refine ⟨biUnion_subset.mpr fun I hi => (hp I).1.trans (component_linked hi),?_⟩
    intro T ht U hu hne
    obtain ⟨I,hi,ht⟩ := mem_biUnion.mp ht
    obtain ⟨J,hj,hu⟩ := mem_biUnion.mp hu
    by_cases hh : I = J
    · subst J
      exact (hp I).2 ht hu hne
    exact sep I hi J hj hh T ht U hu
  refine le_trans ?_ (weight_le hpack)
  rw [anchorWeight,sum_biUnion hd]
  apply sum_le_sum
  intro I hi
  rw [← he I,anchorWeight]
  exact sum_le_sum fun T _ => component_weight hi T

end
end Tuza


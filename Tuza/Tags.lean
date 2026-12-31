import Tuza.Released

/-!
# Uniqueness of red classes

The closing of a block is its key even when that closing is an input.
The same assertions therefore apply to every edge in a block, before
restricting the incidence relation to red edges.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {i : PageGroup (Sym2 V)}
  {r r' q q' : Sym2 V}

/-- The class relation, stated independently of cut payments. -/
abbrev TagKey (r q : Sym2 V) : Prop :=
  (r ∉ extended G F ∧ r = q) ∨
    ∃ g ∈ C.B, q = C.extra g ∧ r ∈ insert (C.extra g) (support g)

theorem block_subset_extended (hi : i ∈ C.B) :
    insert (C.extra i) (support i) ⊆ extended G F := by
  apply insert_subset
  · exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨i,C.sub hi,(C.closes _ hi).1⟩,
        fun hc => (C.closes _ hi).2 (core_subset F hc)⟩)
  · exact Subset.trans (support_subset_occupied (mem_filter.mp (C.sub hi)).1) subset_union_left

theorem tag_exterior (hr : r ∉ extended G F) (hq : C.TagKey r q) : r = q := by
  rcases hq with h | ⟨g,hg,_,hrg⟩
  · exact h.2
  exact False.elim (hr (C.block_subset_extended hg hrg))

theorem tag_block (hf : IsFeasible (triangles G) F) (hi : i ∈ C.B)
    (hr : r ∈ insert (C.extra i) (support i)) (hq : C.TagKey r q) : q = C.extra i := by
  rcases hq with h | ⟨g,hg,rfl,hrg⟩
  · exact False.elim (h.1 (C.block_subset_extended hi hr))
  apply congrArg C.extra
  by_contra hne
  exact disjoint_left.mp (hf.blocks_disjoint C.sub C.closes C.injective hg hi hne) hrg hr

theorem tag_same_block (hf : IsFeasible (triangles G) F) (hi : i ∈ C.B)
    (hr : r ∈ insert (C.extra i) (support i)) (hr' : r' ∈ insert (C.extra i) (support i))
    (hq : C.TagKey r q) (hq' : C.TagKey r' q') : q = q' :=
  (C.tag_block hf hi hr hq).trans (C.tag_block hf hi hr' hq').symm

theorem tag_unique (hf : IsFeasible (triangles G) F)
    (hq : C.TagKey r q) (hq' : C.TagKey r q') : q = q' := by
  rcases hq with ⟨hr,rfl⟩ | ⟨g,hg,rfl,hrg⟩
  · exact C.tag_exterior hr hq'
  exact (C.tag_block hf hg hrg hq').symm

/-- Distinct keys force different red edges and exclude a common block. -/
theorem tag_separation (hf : IsFeasible (triangles G) F)
    (hq : C.TagKey r q) (hq' : C.TagKey r' q') (hne : q ≠ q') :
    r ≠ r' ∧ ∀ i ∈ C.B, r ∈ insert (C.extra i) (support i) →
      r' ∉ insert (C.extra i) (support i) := by
  constructor
  · rintro rfl
    exact hne (C.tag_unique hf hq hq')
  · exact fun _ hi hr hr' => hne (C.tag_same_block hf hi hr hr' hq hq')

end Tuza.ColorPlan

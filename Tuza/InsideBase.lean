import Tuza.BaseOpening

/-! # A base witness need not have an external tip

Its only edge among the removed singles is the demand itself. If its
tip is internal, a basic witness with an external tip avoids it as soon
as the two demands differ.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {U : PageGroup (Sym2 V)} {a b u : V} {e f d r : Sym2 V}

def DeletedSingles (D H : GroupFamily (Sym2 V)) : Prop :=
  D ⊆ H ∧ ∀ j ∈ D, j.card = 1

omit [Fintype V] in
theorem DeletedSingles.core_mem (L : DeletedSingles D H) (hm : f ∈ occupied D) :
    f ∈ core H := by
  obtain ⟨g,hg,hf⟩ := mem_biUnion.mp hm
  obtain ⟨q,rfl⟩ := card_eq_one.mp (L.2 g hg)
  exact mem_biUnion.mpr ⟨_,L.1 hg,by simpa using hf⟩

omit [DecidableEq V] [Fintype V] in
theorem DeletedSingles.not_book (L : DeletedSingles D H) (hb : U ∈ books H) : U ∉ D := by
  intro hh
  have := L.2 U hh
  have := (mem_filter.mp hb).2
  omega

omit [Fintype V] in
theorem DeletedSingles.remaining (L : DeletedSingles D H) (hd : d ∉ core H)
    (hm : d ∈ occupied H) : d ∈ occupied (H \ D) := by
  obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hm
  exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun hh =>
    hd (L.core_mem (support_subset_occupied hh hdi))⟩,hdi⟩

theorem HasBasicTip.repeated (w : C.HasBasicTip a b u) (L : DeletedSingles D H)
    (hsub : F \ C.B ⊆ H) (he : s(a,b) ∈ occupied D)
    (hd : d ∉ core H) (hd' : d ∈ extended G F)
    (hm : d ∈ tri a b u) : d ∈ occupied (H \ D) := by
  obtain ⟨k,_,hk,f,hf,heq⟩ := w
  rw [heq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact False.elim (hd (L.core_mem he))
  · exact L.remaining hd (occupied_mono hsub (mem_sdiff.mp hf).1)
  · exact False.elim (hk hd')

theorem BaseOpening.only (R : BaseOpening G H U T e d) (h : IsFeasible (triangles G) H)
    (L : DeletedSingles D H) (hm : f ∈ occupied D) (ht : f ∈ T) : f = e := by
  refine (R.old f ht (occupied_mono L.1 hm)).resolve_right ?_
  intro hf
  obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hm
  have heq := h.owner (L.1 hj) (mem_filter.mp R.book).1 hfj (fixed_subset _ hf)
  exact L.not_book R.book (heq ▸ hj)

omit [Fintype V] in
theorem separate_inside_or_out {x y v : V} {X : Finset V} (ha : a ∈ X) (hb : b ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) (hv : v ∉ X)
    (hne : s(x,y) ≠ s(a,b)) (hn : s(x,y) ∉ tri a b u)
    (ht : v ≠ u ∨ (x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b)) :
    Disjoint (tri x y v) (tri a b u) := by
  by_cases hu : u ∈ X
  · exact outside_clear hv (on_triangle ha hb hu) hn
  · exact outside_separate hx hy ha hb hv hu hne ht

end Tuza.ColorPlan

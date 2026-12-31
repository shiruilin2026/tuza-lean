import Tuza.Joint18Length

/-! # Pairs of actual D′ rules are forced by their common short triangles -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
/-- One D′ rule per selected single. No matching is supplied. -/
structure PrimeBatch (C : ColorPlan G F) (J : Type*) where
  single : J → Edges V
  unique : Function.Injective single
  request : J → Edges V
  contact : J → Edges V
  long : J → Sym2 V
  short : J → Sym2 V
  shared : J → Sym2 V
  rule : ∀ i, C.PrimeRule (single i) (request i) (contact i) (long i) (short i) (shared i)
  different : ∀ i, short i ≠ long i

namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

def pairs := (univ.image B.request).filter
  fun T => ∃ i j, i ≠ j ∧ B.request i = T ∧ B.request j = T

def singlesLeft := univ.filter (fun i => B.request i ∉ B.pairs)

theorem paired_iff : B.request i ∈ B.pairs ↔ ∃ j, j ≠ i ∧ B.request j = B.request i := by
  constructor
  · intro hi
    obtain ⟨j,k,hjk,hj,hk⟩ := (mem_filter.mp hi).2
    by_cases hh : j = i
    · subst j
      exact ⟨k,hjk.symm,hk⟩
    exact ⟨j,hh,hj⟩
  rintro ⟨j,hn,he⟩
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),j,i,hn,he,rfl⟩

omit [Fintype J] in
theorem contained (i : J) : B.short i ∈ B.request i := by
  obtain ⟨_,_,_,_,_,ht⟩ := C.mem_basicTriangles.mp (B.rule i).primary
  rw [ht]; simp

include h
omit [Fintype J] in
theorem short_inj : Function.Injective B.short := by
  intro i j he
  apply B.unique
  exact singleton_injective (h.feasible.owner (B.rule i).single (B.rule j).single
    (show B.short i ∈ support {B.single i} by simpa using (B.rule i).short)
    (by rw [he]; simpa using (B.rule j).short))

omit [Fintype J] in
theorem edge_at_partner (hn : i ≠ j) (he : B.request j = B.request i)
    {p q : Sym2 V} (ho : q ∉ extended G F) (ht : B.request i = {B.short i,p,q}) :
    B.short j = p := by
  have hm := B.contained j
  rw [he,ht,mem_insert,mem_insert,mem_singleton] at hm
  exact (hm.resolve_left (fun hh => hn (B.short_inj h hh).symm)).resolve_right
    (fun hh => ho (mem_union_left _ (IsFeasible.single_sub (B.rule j).single
      (hh ▸ (B.rule j).short))))

omit [Fintype J] in
theorem no_third (hn : i ≠ j) (he : B.request j = B.request i)
    (hk : B.request k = B.request i) : k = i ∨ k = j := by
  by_cases hh : k = i
  · exact .inl hh
  obtain ⟨_,_,_,_,ho,ht⟩ := C.mem_basicTriangles.mp (B.rule i).primary
  exact .inr (B.short_inj h ((B.edge_at_partner h (Ne.symm hh) hk ho ht).trans
    (B.edge_at_partner h hn he ho ht).symm))

omit [Fintype J] in
theorem face {x y : V} (he : s(x,y) ∈ B.single i) : ∃ z, B.single i = tri x y z := by
  obtain ⟨a,b,c,_,_,_,ht⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ (B.rule i).single).subset (mem_singleton_self _))
  rw [ht] at he ⊢
  exact page_form he

end PrimeBatch

end
end Tuza.ColorPlan


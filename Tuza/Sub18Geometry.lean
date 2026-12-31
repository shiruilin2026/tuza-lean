import Tuza.Unified18Address

/-! # Recovering the three short patterns from actual nominated D′ receipts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests

theorem Nomination.mixed {N : C.Nomination} {Z : C.Short19Request}
    (hv : IsFeasible (triangles G) F) (hs : Z.source ≠ Z.dest.val)
    (he : N.demand ∈ Z.source) {q : Sym2 V} (ht : q ∈ Z.contact) (hq : q ∈ N.contact) :
    ∃ y, C.ShortMixed N.b N.x N.a y Z.demand Z.other Z.red := by
  have P := Z.joined
  have A : C.CommonContact Z.source Z.dest.val Z.demand Z.other Z.red :=
    ⟨P.left,P.right,hs,P.first,P.second,.inl P.outer,P.contact⟩
  apply N.use.short_mixed hv A he P.outer
  rw [Short19Request.contact,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact .inl (N.own_demand hv P.left P.first hq)
  · exact (hs (N.owner hv P.left he P.right P.second hq)).elim
  rw [Nomination.contact,book_sides,mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with hh|hh|hh
  · exact (P.outer (mem_union_left _ (hh.symm ▸
      in_old_support (mem_sdiff.mp (N.use.base.blue hv)).1))).elim
  · exact (P.outer (mem_union_left _ (IsFeasible.single_sub P.left (hh.symm ▸ he)))).elim
  exact .inr hh

open FullCut Tuza.Requests
namespace PrimeBatch
variable (E : C.PrimeBatch J) (h : IsOptimal (triangles G) F)
    (he : ∀ i, E.single i ∉ C.scarceSites)
    (d : E.singlesLeft → C.scarceSites)
    (hm : ∀ i : E.singlesLeft, ¬Disjoint (E.request i) (d i).val)
    (i : E.singlesLeft)

include he hm h
theorem mixed :
    let N := E.row h i
    let Z := E.sendTo h he d hm i
    ∃ y, C.ShortMixed N.b N.x N.a y Z.demand Z.other Z.red := by
  let Z := E.sendTo h he d hm i
  have hs : Z.source = E.single i := (E.destination h he d hm i).choose_spec.1
  obtain ⟨_,_,P⟩ := (E.rule i).payment
  apply Nomination.mixed (q := E.shared i) h.feasible
  · rw [hs]
    exact fun hh => he i (hh.symm ▸ Z.dest.property)
  · rw [hs]
    exact E.demand h i (E.row_contact h i)
  · rw [E.sent]
    exact P.left
  rw [E.row_contact]
  exact P.right

end PrimeBatch

end
end Tuza.ColorPlan


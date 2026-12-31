import Tuza.TicketCoverage

/-! # Joint payments on all original released bases

Indexing by the actual released books counts the 14-unit ticket
exactly once. The base-edge purchases are disjoint even if several
demands rely on the same book.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}

structure Register (C : ColorPlan G F) where
  data : C.release → Tickets.Tests V
  base : ∀ i, s((data i).b,(data i).x) ∈ fixedEdges i.val
  portfolio : ∀ i, C.TicketPortfolio (data i)

namespace Register
variable (R : C.Register) (h : IsFeasible (triangles G) F)

def edge (i : C.release) := s((R.data i).b,(R.data i).x)

def edges (b : Bool) (c : V → Bool) :=
  univ.biUnion fun i => (R.portfolio i).edges b c

def outlay : ℚ :=
  72 * (𝔼 c, ((R.edges true c).card : ℚ)) + 44 * (𝔼 c, ((R.edges false c).card : ℚ))

def debit : ℚ := ∑ i, (R.portfolio i).localDebit

def charge : ℚ := ∑ i, (R.portfolio i).select.2

theorem uses (i : C.release) : C.TicketBase (R.data i).b (R.data i).x := by
  obtain ⟨d,hd,_⟩ := C.input _ i.property
  exact ⟨d,_,i.property,R.base i,hd⟩

theorem subset (b : Bool) (c : V → Bool) : R.edges b c ⊆ bases C.release := by
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  unfold TicketPortfolio.edges at hi
  split at hi
  · obtain rfl := mem_singleton.mp hi
    exact mem_biUnion.mpr ⟨i,(by
      have hg := (mem_filter.mp (C.ordinary i.property)).2
      exact mem_filter.mpr ⟨i.property,hg⟩),R.base i⟩
  simp at hi

include h

theorem distinct : Function.Injective R.edge := by
  intro i j he
  have hin (i : C.release) := (mem_sdiff.mp (mem_filter.mp (C.ordinary i.property)).1).1
  exact Subtype.ext (h.owner (hin i) (hin j) (fixed_subset _ (R.base i))
    (show R.edge i ∈ support j.val by rw [he]; exact fixed_subset _ (R.base j)))

theorem edges_card (b : Bool) (c : V → Bool) :
    (R.edges b c).card = ∑ i, ((R.portfolio i).edges b c).card := by
  have hu (i : C.release) {e : Sym2 V} (he : e ∈ (R.portfolio i).edges b c) : e = R.edge i := by
    unfold TicketPortfolio.edges at he
    split at he
    · exact mem_singleton.mp he
    simp at he
  refine card_biUnion ?_
  intro i _ j _ hn
  exact disjoint_left.mpr fun e he hf => hn (R.distinct h ((hu _ he).symm.trans (hu _ hf)))

theorem outlay_eq : R.outlay = ∑ i, (R.portfolio i).outlay := by
  simp only [outlay,TicketPortfolio.outlay,R.edges_card h,Nat.cast_sum,expect_sum_comm,
    sum_add_distrib,← mul_sum]

omit h in
theorem budget (ho : IsOptimal (triangles G) F) :
    R.outlay + R.debit ≤ 14 * C.release.card + R.charge := by
  rw [R.outlay_eq ho.feasible,debit,← sum_add_distrib]
  have hh := sum_le_sum (s := univ) (fun i _ => (R.portfolio i).budget ho)
  simpa [sum_add_distrib,charge,mul_comm] using hh

def index (i : Fin C.release.card) : C.release := C.release.equivFin.symm i

def joint (i : Fin C.release.card) : ℝ := (R.portfolio (index i)).select.1

def contribution (i : Fin C.release.card) : ℝ := (R.portfolio (index i)).select.2

omit h in
theorem quote (ho : IsOptimal (triangles G) F) (i : Fin C.release.card) :
    Credits.PricedBase (R.joint i) (R.contribution i) := (R.portfolio _).quote ho

theorem joint_sum : ∑ i, R.joint i = ((R.outlay + R.debit : ℚ) : ℝ) := by
  rw [R.outlay_eq h,debit,← sum_add_distrib,Rat.cast_sum]
  simp_rw [TicketPortfolio.account]
  exact Equiv.sum_comp C.release.equivFin.symm (fun i => ((R.portfolio i).select.1 : ℝ))

end Register
end
end Tuza.ColorPlan

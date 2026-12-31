import Tuza.Sub18SavingsTotal

/-! # Per-book charges when a late use and a restricted nomination meet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


namespace TicketSheet
variable (A : C.TicketSheet J) (h : IsOptimal (triangles G) F) (H : A.NoBoth)
    (i : C.release)

def reserveRate (hv : IsFeasible (triangles G) F) (i : C.release) :=
  let P := A.portfolio hv A.plain i
  ∑ a ∈ P.I, P.requestRate a

theorem reserve_sum (hv : IsFeasible (triangles G) F) :
    (∑ i, A.reserveRate hv i) =
      (∑ j ∈ A.pairedRows, A.requestRate hv A.plain j) +
      ∑ j ∈ A.unpairedRows, A.unpairedRate j := by
  rw [← sum_congr rfl (fun j hj => A.unpaired_eq hv A.plain hj)]
  unfold pairedRows unpairedRows
  rw [sum_filter_add_sum_filter_not]
  have hp (i : C.release) :
      A.reserveRate hv i =
        ∑ j ∈ A.primes, if (A.row j).book = i then A.requestRate hv A.plain j else 0 := by
    rw [← sum_filter]
    have hh : (A.portfolio hv A.plain i).I =
        (A.primes.filter (fun j => (A.row j).book = i)).image (fun j => (A.row j).a) := by
      change A.rangeAt i .prime = _
      simp only [rangeAt,primes,filter_filter,and_comm]
    unfold reserveRate
    dsimp only
    rw [hh,sum_image]
    · refine sum_congr rfl fun j hj => ?_
      unfold requestRate
      rw [(mem_filter.mp hj).2]
    intro k hk l hl he
    exact A.at_pair k hv ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) he
  simp_rw [hp]
  rw [sum_comm]
  simp

include H
theorem noneBoth : A.rangeAt i .both = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨j,_,hj,_⟩ := (A.belongs i).mp hx
  exact H j hj

theorem per_book :
    (A.portfolio h.feasible A.plain i).outlay + A.reserveRate h.feasible i ≤
      14 + (A.portfolio h.feasible A.plain i).gross := by
  let P := A.portfolio h.feasible A.plain i
  have hn : ¬ P.rebate := by
    intro hr
    have hx : (A.rangeAt i .both).card = 2 := hr.2.2.2.1.1
    rw [A.noneBoth H i,card_empty] at hx
    contradiction
  have he : P.localDebit = P.individualDebit := by
    simp [TicketPortfolio.localDebit,TicketPortfolio.individualDebit,hn]
  change P.outlay + (∑ a ∈ P.I, P.requestRate a) ≤ 14 + P.gross
  linarith only [P.receipt,P.budget h,P.request_sum,he]

end TicketSheet

end
end Tuza.ColorPlan


import Tuza.Joint18Assembly

/-! # Section 18. Exact request transfers on the mixed register

The restriction to 10.75 occurs only at the two-use base with a single
light use and a single unpaired D′ use.  In particular no G use may be
present. The full 12 is available for an unpaired request in the G case.
Paired prices and cancellations are unchanged.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J]

namespace TicketPortfolio
variable (P : C.TicketPortfolio D)

def rate18 (a : V) : ℚ :=
  if P.Z.Nonempty ∧ a ∉ P.paired then 12 else P.requestRate a

theorem requests18 :
    (∑ a ∈ P.I, P.rate18 a) ≤ P.individualDebit + P.allowance := by
  by_cases hz : P.Z.Nonempty
  · have hn : ¬ P.pairedMode := fun hp => hp.2.1 hz
    have cap (a : V) : P.rate18 a ≤ 29/2 := by
      unfold rate18
      split
      · norm_num
      exact P.request_cap hn a
    rw [individualDebit,ite_eq_right hn,zero_add,allowance,ite_eq_left (.inr hz)]
    exact (sum_le_sum (s := P.I) (fun a _ => cap a)).trans (by simp [mul_comm])
  simpa [rate18,hz] using P.request_sum

/-- The 14 units of this particular released base count once, with a
deduction for one joint reciprocal substitution whenever it occurs. -/
theorem base18 (h : IsOptimal (triangles G) F) :
    P.outlay - 72 * mass P.switch + (∑ a ∈ P.I, P.rate18 a) ≤ 14 + P.gross := by
  linarith only [P.budget h,P.net,P.receipt,P.requests18]

end TicketPortfolio

namespace TicketSheet
variable (A : C.TicketSheet J) (hv : IsFeasible (triangles G) F) (U : A.Reserve)

def restricted18 (i : C.release) : Prop :=
  (A.rangeAt i .prime).card = 1 ∧ (A.rangeAt i .late) = ∅ ∧
  (A.rangeAt i .both).card = 0 ∧ (A.rangeAt i .heads).card = 0 ∧
  (A.rangeAt i .light).card = 1

def tariff18 (j : J) : ℚ :=
  if A.restricted18 (A.row j).book then 43/4 else 12

def rate18 (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) : ℚ :=
  (A.portfolio hv U (A.row j).book).rate18 (A.row j).a

theorem paired18 {j} (hj : j ∈ A.pairedRows) :
    A.rate18 hv U j = A.requestRate hv U j := by
  have hp : (A.row j).a ∈ (A.portfolio hv U (A.row j).book).paired :=
    (A.paired _).mpr ⟨j,rfl,(mem_filter.mp hj).2,rfl⟩
  simp [rate18,TicketPortfolio.rate18,hp,requestRate]

theorem unpaired18 {j} (hj : j ∈ A.unpairedRows) :
    A.rate18 hv U j = A.tariff18 j := by
  have hn : (A.row j).a ∉ (A.portfolio hv U (A.row j).book).paired := by
    intro ha
    obtain ⟨k,hk,hp,he⟩ := (A.paired _).mp ha
    obtain rfl := A.at_pair k hv hk he
    exact (mem_filter.mp hj).2 hp
  rw [rate18,TicketPortfolio.rate18]
  change (if (A.rangeAt (A.row j).book .late).Nonempty ∧ _ then _ else A.requestRate hv U j) = _
  rw [A.unpaired_eq hv U hj]
  simp only [tariff18,restricted18,unpairedRate,Credits.singleAllowance,hn,not_false_eq_true,and_true,nonempty_iff_ne_empty]
  by_cases hz : A.rangeAt (A.row j).book .late = ∅ <;>
    by_cases hp : (A.rangeAt (A.row j).book .prime).card = 1 <;> simp [hz,hp]

theorem sum18 :
    (∑ i, ∑ a ∈ (A.portfolio hv U i).I, (A.portfolio hv U i).rate18 a) =
      (∑ j ∈ A.pairedRows, A.requestRate hv U j) + ∑ j ∈ A.unpairedRows, A.tariff18 j := by
  rw [← sum_congr rfl (fun j hj => A.unpaired18 hv U hj),
      ← sum_congr rfl (fun j hj => A.paired18 hv U hj)]
  unfold pairedRows unpairedRows
  rw [sum_filter_add_sum_filter_not]
  have hp (i : C.release) :
      (∑ a ∈ (A.portfolio hv U i).I, (A.portfolio hv U i).rate18 a) =
        ∑ j ∈ A.primes, if (A.row j).book = i then A.rate18 hv U j else 0 := by
    rw [← sum_filter]
    have hh : (A.portfolio hv U i).I =
        (A.primes.filter (fun j => (A.row j).book = i)).image (fun j => (A.row j).a) := by
      change A.rangeAt i .prime = _
      simp only [rangeAt,primes,filter_filter,and_comm]
    rw [hh,sum_image]
    · refine sum_congr rfl fun j hj => ?_
      unfold rate18
      rw [(mem_filter.mp hj).2]
    intro k hk l hl he
    exact A.at_pair k hv ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) he
  simp_rw [hp]
  rw [sum_comm]
  simp

theorem row_cap18 :
    (∑ j ∈ A.pairedRows, A.requestRate hv U j) + (∑ j ∈ A.unpairedRows, A.tariff18 j)
      ≤ (A.register hv U).individuals + (A.register hv U).allowance := by
  rw [← A.sum18 hv U]
  have ht := sum_le_sum (s := univ) fun i _ => (A.portfolio hv U i).requests18
  rw [sum_add_distrib] at ht
  exact ht

end TicketSheet
end
end Tuza.ColorPlan

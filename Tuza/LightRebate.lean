import Tuza.LightPortfolio
import Tuza.BulkRegister

/-! # Charging the light-user rebate through the shared register -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace Register
variable (R : C.Register)

include h in
theorem light_total (hl : ∀ i, (R.portfolio i).L = ∅)
    (hp : ∀ i, Disjoint (R.portfolio i).I (R.portfolio i).paired) :
    R.netCost + 1/4 * (∑ i, ((R.portfolio i).B.card : ℚ)) ≤ 14 * C.release.card + R.gross := by
  have hh : R.netCost ≤ R.outlay := by
    unfold netCost outlay
    refine add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ => ?_)
      (by norm_num)) le_rfl
    rw [increase,R.edges_card h.feasible,Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    unfold TicketPortfolio.increment
    split <;> simp
  have hu := sum_le_sum (s := univ) (fun i _ => (R.portfolio i).light_outlay h (hl i) (hp i))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← R.outlay_eq h.feasible] at hu
  exact (add_le_add hh le_rfl).trans (by simpa [gross,mul_comm] using hu)

end Register

namespace TicketSheet
variable (A : C.TicketSheet J) (U : A.Reserve)
include h in
theorem light_budget (hr : A.Unpaired) :
    (A.register h.feasible U).netCost + 1/4 * (∑ j, if (A.row j).role = .light then
      (1 : ℚ) else 0) ≤ 14 * C.release.card + ∑ j, (A.row j).role.rate := by
  have hl (i : C.release) : (A.portfolio h.feasible U i).L = ∅ := by
    refine eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨j,_,hj,_⟩ := (A.belongs i).mp ha
    exact hr.1 j hj
  have hp (i : C.release) :
      Disjoint (A.portfolio h.feasible U i).I (A.portfolio h.feasible U i).paired := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨j,hj,hj',he⟩ := (A.belongs i).mp ha
    obtain ⟨k,hk,hk',hf⟩ := (A.paired i).mp hb
    obtain rfl := A.at_pair j h.feasible (hj.trans hk.symm) (he.trans hf.symm)
    exact Bool.false_ne_true ((hr.2 j hj').symm.trans hk')
  have hh := (A.register h.feasible U).light_total h hl hp
  have hc : (∑ i, (((A.register h.feasible U).portfolio i).B.card : ℚ)) =
      ∑ j, if (A.row j).role = .light then (1:ℚ) else 0 := by
    change (∑ i, ((A.rangeAt i .light).card : ℚ)) = _
    simp_rw [A.at_count _ h.feasible]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : (A.row j).role = .light <;> simp [hj]
  rw [hc,A.rate_sum h.feasible U] at hh
  exact hh

end TicketSheet
end
end Tuza.ColorPlan

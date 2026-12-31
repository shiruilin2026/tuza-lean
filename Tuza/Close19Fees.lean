import Tuza.Close19Rebate
import Tuza.Joint18Schedule

/-! # Returning the unpaired allowance to each exterior sender

The §18 ledger is used exactly once. The new fee subtracts the
guaranteed allowance from each unpaired prime nomination, including
the case of a single prime and a single light on the same base.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def TicketRole.reserved19 (r : TicketRole) : ℚ := if r = .prime then 43/4 else 0

def TicketSite.after19 (A : C.TicketSite S) : ℚ :=
  A.fee - ∑ j, (A.request j).role.reserved19

theorem TicketSite.after19_le (A : C.TicketSite S) : A.after19 ≤ A.fee := by
  apply sub_le_self
  exact sum_nonneg fun _ _ => by unfold TicketRole.reserved19; split <;> norm_num

namespace TicketSheet
variable (A : C.TicketSheet J) (hf : IsFeasible (triangles G) F)

include hf in
theorem reserved19_le (H : A.Unpaired) :
    (∑ j, (A.row j).role.reserved19) ≤ (A.register hf A.plain).allowance := by
  have ha := A.row_cap hf A.plain
  have he : A.pairedRows = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    obtain ⟨hp,hp'⟩ := mem_filter.mp hj
    exact Bool.false_ne_true ((H.2 j (mem_filter.mp hp).2).symm.trans hp')
  have hu : A.unpairedRows = A.primes := by
    exact filter_true_of_mem fun j hj => by rw [H.2 j (mem_filter.mp hj).2];decide
  rw [he,sum_empty,zero_add,H.zero hf,zero_add,hu] at ha
  unfold TicketRole.reserved19
  rw [← sum_filter]
  refine le_trans (sum_le_sum (s := A.primes) (fun j _ => ?_)) ha
  rcases A.unpaired_bounds j with hj|hj <;> rw [hj]
  norm_num

end TicketSheet

namespace RegularIndex
variable (X : C.RegularIndex)
    (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i))

theorem after_fee19 {ι : Type*} [Fintype ι] (A : C.TicketSheet (X.Stubs U R ⊕ ι))
    (hf : IsFeasible (triangles G) F) (H : A.Unpaired)
    (hu : ∀ j, A.row (.inl j) = X.stub U R j) :
    ((∑ i ∈ U, (R i).fee : ℚ) : ℝ) ≤
      (∑ i ∈ U, ((R i).after19 : ℝ)) + (A.register hf A.plain).allowance := by
  have hh := A.reserved19_le hf H
  rw [Fintype.sum_sum_type] at hh
  have hn : 0 ≤ ∑ j : ι, (A.row (.inr j)).role.reserved19 :=
    sum_nonneg fun _ _ => by unfold TicketRole.reserved19; split <;> norm_num
  have hx := (le_add_of_nonneg_right hn).trans hh
  simp_rw [hu] at hx
  rw [← Rat.cast_sum,← Rat.cast_add]
  apply Rat.cast_le.mpr
  have he : (∑ j, (X.stub U R j).role.reserved19) =
      ∑ i ∈ U, ∑ j, ((R i).request j).role.reserved19 := by
    rw [←sum_coe_sort U (fun i => ∑ j, ((R i).request j).role.reserved19)]
    exact Fintype.sum_sigma _
  rw [he] at hx
  simp only [TicketSite.after19,sum_sub_distrib]
  linarith only [hx]

end RegularIndex
end
end Tuza.ColorPlan


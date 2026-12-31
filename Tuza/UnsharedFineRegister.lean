import Tuza.UnsharedFinePortfolio

/-! # A cheaper register for unpaired nominations -/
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

def fine : C.MarkBuy := MarkBuy.pack (C := C) fun i => (R.portfolio i).fine

theorem fine_head (σ c) : R.fine true σ c = R.edges true c := by
  simp [fine,MarkBuy.pack,TicketPortfolio.fine,edges]

include h in
theorem fine_total (hl : ∀ i, (R.portfolio i).L = ∅)
    (hp : ∀ i, Disjoint (R.portfolio i).I (R.portfolio i).paired) :
    markBill (C := C) R.fine + 1/4 * (∑ i, ((R.portfolio i).B.card : ℚ)) +
      29/32 * (∑ i, ((R.portfolio i).M.card : ℚ)) ≤ 14 * C.release.card + R.gross := by
  have hu := sum_le_sum (s := univ) (fun i _ => (R.portfolio i).fine_outlay h (hl i) (hp i))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hu
  refine (add_le_add (add_le_add (MarkBuy.pack_bound (C := C) (fun i => (R.portfolio i).fine))
    le_rfl) le_rfl).trans ?_
  simpa [gross,sum_add_distrib,mul_comm] using hu

end Register

namespace TicketSheet
variable (A : C.TicketSheet J) (U : A.Reserve) (hv : IsFeasible (triangles G) F)

include hv in
theorem fine_hit (hr : A.Unpaired) (j : J) (σ : C.B → Fin 3) {coin : Bool}
    (hm : (A.row j).required coin c) :
    ¬Disjoint (A.row j).contact ((A.register hv U).fine coin σ c) := by
  let R := A.register hv U
  let i := (A.row j).book
  have he : R.edge i ∈ R.edges coin c := by
    rw [show R.edge i = (A.row j).base from A.edge j hv U]
    exact A.serves j hv U hm (hr.none_alone hv j)
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
  have hk' : i = k := by
    apply R.distinct hv
    unfold TicketPortfolio.edges at hk
    split at hk
    · exact mem_singleton.mp hk
    simp at hk
  subst k
  refine not_disjoint_iff.mpr ⟨_,(A.row j).mem_base,mem_biUnion.mpr ⟨i,mem_univ _,?_⟩⟩
  rw [← A.edge j hv U]
  change R.edge i ∈ (R.portfolio i).fine coin σ c
  simp only [TicketPortfolio.fine]
  split
  case isFalse => exact hk
  rename_i hdis
  obtain ⟨rfl,hZ,hI⟩ := hdis
  exfalso
  have hu := hm.2
  have ht := A.member j
  cases h : (A.row j).role <;> rw [h] at hu ht
  · exact hr.1 j h
  · exact Bool.false_ne_true hu.1
  · exact Bool.false_ne_true hu
  · exact notMem_empty _ (hI ▸ (show _ ∈ (R.portfolio i).I from ht))
  exact notMem_empty _ (hZ ▸ (show _ ∈ (R.portfolio i).Z from ht))

include h in
theorem fine_budget (hr : A.Unpaired) :
    markBill (C := C) (A.register h.feasible U).fine + 1/4 * (∑ j, if (A.row j).role = .light then
      (1 : ℚ) else 0) + 29/32 * (∑ j, if (A.row j).role = .heads then (1:ℚ) else 0) ≤ 14 * C.release.card + ∑ j, (A.row j).role.rate := by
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
  have hh := (A.register h.feasible U).fine_total h hl hp
  have hc : (∑ i, (((A.register h.feasible U).portfolio i).B.card : ℚ)) =
      ∑ j, if (A.row j).role = .light then (1:ℚ) else 0 := by
    change (∑ i, ((A.rangeAt i .light).card : ℚ)) = _
    simp_rw [A.at_count _ h.feasible]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : (A.row j).role = .light <;> simp [hj]
  have hd : (∑ i, (((A.register h.feasible U).portfolio i).M.card : ℚ)) =
      ∑ j, if (A.row j).role = .heads then (1:ℚ) else 0 := by
    change (∑ i, ((A.rangeAt i .heads).card : ℚ)) = _
    simp_rw [A.at_count _ h.feasible]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : (A.row j).role = .heads <;> simp [hj]
  rw [hc,hd,A.rate_sum h.feasible U] at hh
  exact hh

end TicketSheet
end
end Tuza.ColorPlan

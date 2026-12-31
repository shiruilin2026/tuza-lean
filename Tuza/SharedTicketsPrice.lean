import Tuza.SharedTicketsServe

/-! # Joint budget and precise residual D′ request allowances -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace TicketPortfolio
variable {D : Tickets.Tests V} (P : C.TicketPortfolio D)

def gross : ℚ := P.contribution + 14 * P.Z.card + 28 * P.I.card

/-- For two collective users with one unpaired request the split is
14.5 plus 12. In individual mode the requests are in individualDebit. -/
def allowance : ℚ :=
  if 9 ≤ P.count ∨ P.Z.Nonempty then 29/2 * P.I.card
  else if P.I = ∅ ∨ P.pairedMode then 0
  else if P.I.card = 1 then Credits.singleAllowance P.L.card P.M.card P.B.card
  else if P.I.card = 2 then 53/2
  else 29/2 * P.I.card

theorem allowance_nonneg : 0 ≤ P.allowance := by
  unfold allowance Credits.singleAllowance
  split_ifs <;> positivity

theorem receipt : P.select.2 + P.allowance = P.gross := by
  unfold gross select allowance
  by_cases hm : 9 ≤ P.count
  · simp only [hm,true_or,↓reduceIte,many]
    ring
  by_cases hz : P.Z.Nonempty
  · rw [ite_eq_right hm,dite_eq_left hz,ite_eq_left (Or.inr hz)]
    unfold mixedPolicy
    ring
  rw [ite_eq_right hm,dite_eq_right hz,ite_eq_right (not_or.mpr ⟨hm,hz⟩)]
  have he := not_nonempty_iff_eq_empty.mp hz
  by_cases hi : P.I = ∅
  · rw [ite_eq_left hi,ite_eq_left (Or.inl hi)]
    unfold basic
    rw [he,hi]
    split <;> simp
  by_cases hp : P.I.card ≤ 2 ∧ P.I ⊆ P.paired
  · have hq : P.pairedMode := ⟨hm,hz,hi,hp⟩
    rw [ite_eq_right hi,ite_eq_left hp,ite_eq_left (Or.inr hq)]
    simp only [pairPolicy,he,card_empty,Nat.cast_zero]
    ring
  have hq : ¬ P.pairedMode := fun hh => hp hh.2.2.2
  rw [ite_eq_right hi,ite_eq_right hp,ite_eq_right (not_or.mpr ⟨hi,hq⟩)]
  simp only [collective,he,card_empty,Nat.cast_zero]
  split_ifs <;> simp_all only [Nat.cast_ofNat,Nat.cast_one] <;> ring

end TicketPortfolio

namespace Register
variable (R : C.Register)

def allowance : ℚ := ∑ i, (R.portfolio i).allowance
def gross : ℚ := ∑ i, (R.portfolio i).gross

theorem receipt : R.charge + R.allowance = R.gross := by
  unfold charge allowance gross
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (R.portfolio i).receipt

theorem allowance_nonneg : 0 ≤ R.allowance :=
  sum_nonneg fun i _ => (R.portfolio i).allowance_nonneg

end Register

namespace TicketSheet
variable (A : C.TicketSheet J) (j : J) (i : C.release) (hv : IsFeasible (triangles G) F)

variable (U : A.Reserve)

include hv

theorem at_count (r : TicketRole) :
    ((A.rangeAt i r).card : ℚ) =
      ∑ j, if (A.row j).book = i ∧ (A.row j).role = r then (1 : ℚ) else 0 := by
  rw [rangeAt,card_image_of_injOn,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  intro u hu v hv' he
  exact A.at_pair u hv ((mem_filter.mp hu).2.1.trans (mem_filter.mp hv').2.1.symm) he

theorem rate_sum : (A.register hv U).gross = ∑ j, (A.row j).role.rate := by
  have he (i) : (A.portfolio hv U i).gross =
      ∑ j, if (A.row j).book = i then (A.row j).role.rate else 0 := by
    simp only [TicketPortfolio.gross,TicketPortfolio.contribution,Credits.C,portfolio,
      A.at_count _ hv,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    cases hr : (A.row u).role <;> by_cases hm : (A.row u).book = i <;>
      norm_num [TicketRole.rate,hm]
  change ∑ i, (A.portfolio hv U i).gross = _
  simp_rw [he]
  rw [sum_comm]
  simp

theorem budget :
    (A.register hv U).charge + (A.register hv U).allowance = ∑ j, (A.row j).role.rate :=
  (A.register hv U).receipt.trans (A.rate_sum hv U)

end TicketSheet


end
end Tuza.ColorPlan


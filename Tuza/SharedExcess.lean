import Tuza.SharedBills
import Tuza.ReceiptSavings

/-! # Consequences of the signed excess for all three conclusions -/
namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)

include N hb hm hi


include hr

theorem shared_excess :
    PaperBills G (B ∪ O) ((3 * (X.unitsAfter21 X.paidGZD19 : ℝ) -
      3 * jointCreditGZD19 O B X - X.jointBonus)/12) := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (N.shared_bills21 hb hm hi X).mono
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(X.units_bound21 X.paidGZD19).1,X.sharedCredit_exact]

theorem shared_strict (hp : 0 < packingNumber G) :
    1920 * coveringNumber G + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X +
      X.jointBonus + 1 ≤ 4704 * packingNumber G + 3 * X.unitsAfter21 X.paidGZD19 := by
  have hs := (N.shared_excess hb hm hi X hr).with_excess N.optimal
  rw [←max_add_add_left] at hs
  have hpos : 0 < 459/50 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  apply Nat.succ_le_of_lt
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [(max_le_iff.mp hs).1,hpos]

theorem shared_round_strict (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤
    96 + 3 * jointCreditGZD19 O B X + X.jointBonus) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · have := N.shared_strict hb hm hi X hr hp
    omega
  have := thirteen_fifths_deficit G
  omega

theorem shared_obstruction_strict (h : ¬ Bound49 G) :
    97 + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X + X.jointBonus ≤
      3 * X.unitsAfter21 X.paidGZD19 := by
  unfold Bound49 at h
  have hp : 0 < packingNumber G := by have := thirteen_fifths_deficit G; omega
  have := N.shared_strict hb hm hi X hr hp
  omega

theorem shared_analytic
    (hc : 3 * (X.unitsAfter21 X.paidGZD19 : ℝ) ≤ 3 * jointCreditGZD19 O B X +
      X.jointBonus + 432/25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.shared_excess hb hm hi X hr).absorb N.optimal (by linarith only [hc])

end
end Tuza.NormalBlocks


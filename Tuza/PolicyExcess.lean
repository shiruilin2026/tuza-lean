import Tuza.Extend21Weight
import Tuza.WeightSavings

/-! # The unrounded comparison for the two choices of exterior transfers

The excess below is entirely a function of the chosen graph policy.
A zero upper bound would suffice for the local-bill lemma. Strictness
of the heads gain permits eight additional units for the integer bound.
-/
namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)


def policyExcess (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) : ℝ :=
    X.bestAfter21 (X.paidFour21 all) -
      (10 * (X.discounted (X.paidExt19 all)).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.creditFour21 all +
      5/4 * (X.fifthSites21 (X.paidFour21 all)).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)

def lowerExcess (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) : ℝ :=
  min (policyExcess O B X false) (policyExcess O B X true)

include N hb hm hi

theorem lower_bills :
    PaperBills G (B ∪ O) (lowerExcess O B X) := by
  unfold lowerExcess
  rcases le_total (policyExcess O B X false) (policyExcess O B X true) with h|h
  · rw [min_eq_left h]
    exact N.four_bills21 hb hm hi X false
  rw [min_eq_right h]
  exact N.four_bills21 hb hm hi X true

theorem lower_funded (hc : lowerExcess O B X ≤ 0) :
    PaperBills G (B ∪ O) 0 := (N.lower_bills hb hm hi X).mono hc

theorem lower_savings (hc : lowerExcess O B X ≤ 36/25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.lower_bills hb hm hi X).absorb N.optimal hc

theorem lower_integer {n : ℕ} (hc : lowerExcess O B X ≤ 8 * ((n : ℝ) + 1)) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G + n := by
  by_cases hp : 0 < packingNumber G
  · have hs := (N.lower_bills hb hm hi X).with_excess N.optimal
    rw [←max_add_add_left] at hs
    have hpos : 0 < 459/50 * eta 21 * Real.sqrt (packingNumber G) := by
      unfold eta
      positivity
    apply Nat.le_of_lt_succ
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    linarith only [(max_le_iff.mp hs).1,hpos,hc]
  have := thirteen_fifths_deficit G
  omega

theorem lower_obstruction (hh : ¬Bound49 G) :
    128 * (deficit (triangles G) : ℝ) + 8 < lowerExcess O B X := by
  by_contra! hc
  have := N.lower_integer hb hm hi X (n := 16 * deficit (triangles G))
    (by push_cast; linarith only [hc])
  unfold Bound49 at hh
  omega

open ColorPlan.RegularIndex
omit hb hm hi in
include hr in
theorem lower_debt (all : Bool) :
    lowerExcess O B X ≤ ((X.debtFour21 all : ℝ) - 3 * creditExt19 O B X all -
      X.bonusFour21 all)/48 := by
  have he : lowerExcess O B X ≤ policyExcess O B X all := by
    cases all
    · exact min_le_left _ _
    exact min_le_right _ _
  refine he.trans ?_
  have hd := N.supplement_bound
  rw [← hr] at hd
  unfold policyExcess creditExt19 debtFour21 bonusFour21 creditFour21
  push_cast [Nat.cast_sub hd]
  linarith only [(X.best_bounds21 (X.paidFour21 all)).1,X.sharedCredit_exact,
    X.ext_saving19 X.paidGZD19 all,X.four_saving21 (X.paidExt19 all)]

end
end Tuza.NormalBlocks


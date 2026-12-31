import Tuza.Close19Isolated

/-! # The remaining integer criterion with exact exterior pricing

Units here are forty-eighths of the weighted cost. The former
seven-quarter charge on every hard site is replaced by a five-quarter
charge on isolated large C transfers alone.
-/
namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)


def pricedCost19 {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) (Y : C.ScarceTable) : ℕ :=
  4 * (X.simpleSites (X.paidFour21 all)).card +
  5 * (X.isolated19 all Y).card +
  62 * (X.unresolved (X.paidFour21 all)).card +
  58 * (X.expensive (X.paidFour21 all)).card

def pricedCredit19 (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) : ℕ :=
  12 * jointCreditGZD19 O B X + X.bonusFour21 all +
    27 * ((X.extSites19 X.paidGZD19 all).card - (X.extHard19 X.paidGZD19 all).card) +
    57 * (X.extOutside19 X.paidGZD19 all).card

variable (all : Bool)


variable (Y : C.ScarceTable) (hY : Y.normalized)
open ColorPlan.RegularIndex
include N hr

theorem priced_counts19 :
    pricedExcess19 O B X Y all ≤ (12 * (X.directUnitsSum (X.paidFour21 all) : ℝ) +
      60 * (X.isolated19 all Y).card - pricedCredit19 O B X all)/48 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have hb := X.rebates_lower19 all Y
  unfold exteriorBook19 at hb
  unfold pricedExcess19 plainExcess pricedCredit19 jointCreditGZD19 bonusFour21 creditFour21 extBonus19
  rw [X.ext_discount19]
  push_cast [Nat.cast_sub hd,Nat.cast_sub (X.ext_hard_count19 all)]
  linarith only [X.direct_units_bound (X.paidFour21 all),X.sharedCredit_exact,
    X.ext_saving19 X.paidGZD19 all,X.four_saving21 (X.paidExt19 all),hb]

theorem priced_excess19 :
    pricedExcess19 O B X Y all ≤ (12 * (pricedCost19 X all Y : ℝ) - pricedCredit19 O B X all)/48 := by
  refine (N.priced_counts19 X hr all Y).trans ?_
  have hq := (Nat.cast_le (α := ℝ)).mpr (X.open_cost_split (X.paidFour21 all))
  unfold pricedCost19
  push_cast at hq ⊢
  linarith only [hq]

include hb hm hi hY

theorem priced19_funded (hc : 12 * pricedCost19 X all Y ≤ pricedCredit19 O B X all) :
    PaperBills G (B ∪ O) 0 := by
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hh
  exact (N.priced_bills19 hb hm hi X all Y hY).mono (by linarith only [N.priced_excess19 X hr all Y,hh])

theorem priced19_integer (hc : 12 * pricedCost19 X all Y ≤ pricedCredit19 O B X all + 384) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hh
  simpa using N.priced_integer19 hb hm hi X all Y hY (n := 0)
    (by push_cast; linarith only [N.priced_excess19 X hr all Y,hh])

theorem priced19_obstruction (hh : ¬ Bound49 G) :
    pricedCredit19 O B X all + 6144 * deficit (triangles G) + 385 ≤ 12 * pricedCost19 X all Y := by
  suffices pricedCredit19 O B X all + 6144 * deficit (triangles G) + 384 <
      12 * pricedCost19 X all Y by omega
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [N.priced_obstruction19 hb hm hi X all Y hY hh,N.priced_excess19 X hr all Y]

theorem priced19_main
    (hc : 12 * pricedCost19 X all Y ≤ pricedCredit19 O B X all + 6144 * deficit (triangles G) + 384) :
    Bound49 G := by
  by_contra hh
  have := N.priced19_obstruction hb hm hi X hr all Y hY hh
  omega

theorem priced19_analytic
    (hc : 12 * (pricedCost19 X all Y : ℝ) ≤ pricedCredit19 O B X all +
      1728 / 25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.priced_bills19 hb hm hi X all Y hY).absorb N.optimal (by linarith only [N.priced_excess19 X hr all Y,hc])

end
end Tuza.NormalBlocks



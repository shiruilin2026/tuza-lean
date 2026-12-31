import Tuza.RemainingCosts

/-! # Four counts that suffice for the local lemma and for the main bound -/
namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)


def remainingCost {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) : ℕ :=
  4 * (X.simpleSites (X.paidFour21 all)).card +
  7 * (X.extHard19 X.paidGZD19 all).card +
  62 * (X.unresolved (X.paidFour21 all)).card +
  58 * (X.expensive (X.paidFour21 all)).card

def remainingCredit (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) : ℕ :=
  12 * jointCreditGZD19 O B X + X.bonusFour21 all +
    3 * ((X.extSites19 X.paidGZD19 all).card - (X.extHard19 X.paidGZD19 all).card) +
    57 * (X.extOutside19 X.paidGZD19 all).card

variable (all : Bool)

include N hr in
theorem remaining_excess :
    netExcess O B X ≤ (12 * (remainingCost X all : ℝ) - remainingCredit O B X all)/48 := by
  have H := N.net_counts X hr all
  rw [ext_credit_eq19] at H
  refine H.trans ?_
  have hq := (Nat.cast_le (α := ℝ)).mpr (X.open_cost_split (X.paidFour21 all))
  unfold remainingCost remainingCredit
  push_cast [Nat.cast_sub (X.ext_hard_count19 all)] at hq H ⊢
  linarith only [hq]

include N hb hm hi hr

theorem remaining_funded (hc : 12 * remainingCost X all ≤ remainingCredit O B X all) :
    PaperBills G (B ∪ O) 0 := by
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hh
  exact N.net_funded hb hm hi X (by linarith only [N.remaining_excess X hr all,hh])

theorem remaining_integer (hc : 12 * remainingCost X all ≤ remainingCredit O B X all + 384) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hh
  simpa using N.net_integer hb hm hi X (n := 0)
    (by push_cast; linarith only [N.remaining_excess X hr all,hh])

theorem remaining_obstruction (hh : ¬ Bound49 G) :
    remainingCredit O B X all + 6144 * deficit (triangles G) + 385 ≤ 12 * remainingCost X all := by
  suffices remainingCredit O B X all + 6144 * deficit (triangles G) + 384 <
      12 * remainingCost X all by omega
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [N.net_obstruction hb hm hi X hh,N.remaining_excess X hr all]

theorem remaining_main
    (hc : 12 * remainingCost X all ≤ remainingCredit O B X all + 6144 * deficit (triangles G) + 384) :
    Bound49 G := by
  by_contra hh
  have := N.remaining_obstruction hb hm hi X hr all hh
  omega

theorem remaining_analytic
    (hc : 12 * (remainingCost X all : ℝ) ≤ remainingCredit O B X all +
      1728 / 25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  N.net_savings hb hm hi X (by linarith only [N.remaining_excess X hr all,hc])

end
end Tuza.NormalBlocks


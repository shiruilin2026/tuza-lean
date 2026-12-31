import Tuza.PlainPrices

/-! # Signed excess with the 87-unit cap for remaining eligible sites -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable (X : C.RegularIndex) (E : Finset (Edges V))

variable [Nonempty V] (all : Bool)

include h hi in
theorem plain_solution21 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditFour21 all + 10 * (X.discounted (X.paidExt19 all)).card +
        5/4 * (X.fifthSites21 (X.paidFour21 all)).card ≤
       86 * (singleCount F : ℝ) + (X.directAfter (X.paidFour21 all) + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  rw [← X.four_discount21 (X.paidExt19 all)]
  exact (((X.share_registered h hi).asOpen19.with_ext19 h all).combine
    (X.four_registered21 h _).asOpen19 (X.four_disjoint21 _)).direct_solution
    h hi ((X.priorExt19 all).trans subset_union_left)
    (union_subset (X.domainExt19 h hi all)
      ((X.four_sub21 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K


end
end Tuza.ColorPlan.RegularIndex

namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)

include N hb hm hi


variable (all : Bool)

theorem plain_bills21 :
    PaperBills G (B ∪ O) (X.directAfter (X.paidFour21 all) -
      (10 * (X.discounted (X.paidExt19 all)).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.creditFour21 all +
      5/4 * (X.fifthSites21 (X.paidFour21 all)).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.plain_solution21 N.optimal hi all P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

def plainExcess (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) : ℝ :=
    X.directAfter (X.paidFour21 all) -
      (10 * (X.discounted (X.paidExt19 all)).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.creditFour21 all +
      5/4 * (X.fifthSites21 (X.paidFour21 all)).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)

def netExcess (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) : ℝ :=
  min (plainExcess O B X false) (plainExcess O B X true)

theorem net_bills :
    PaperBills G (B ∪ O) (netExcess O B X) := by
  unfold netExcess
  rcases le_total (plainExcess O B X false) (plainExcess O B X true) with h|h
  · rw [min_eq_left h]
    exact N.plain_bills21 hb hm hi X false
  rw [min_eq_right h]
  exact N.plain_bills21 hb hm hi X true

theorem net_funded (hc : netExcess O B X ≤ 0) :
    PaperBills G (B ∪ O) 0 := (N.net_bills hb hm hi X).mono hc

theorem net_savings (hc : netExcess O B X ≤ 36/25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.net_bills hb hm hi X).absorb N.optimal hc

theorem net_integer {n : ℕ} (hc : netExcess O B X ≤ 8 * ((n : ℝ) + 1)) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G + n := by
  by_cases hp : 0 < packingNumber G
  · have hs := (N.net_bills hb hm hi X).with_excess N.optimal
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

theorem net_obstruction (hh : ¬Bound49 G) :
    128 * (deficit (triangles G) : ℝ) + 8 < netExcess O B X := by
  by_contra! hc
  have := N.net_integer hb hm hi X (n := 16 * deficit (triangles G))
    (by push_cast; linarith only [hc])
  unfold Bound49 at hh
  omega

open ColorPlan.RegularIndex
omit hb hm hi in
include hr in
theorem net_debt (all : Bool) :
    netExcess O B X ≤ ((X.debtFour21 all : ℝ) - 3 * creditExt19 O B X all -
      X.bonusFour21 all - 264 * (X.simpleSites (X.paidFour21 all)).card)/48 := by
  have he : netExcess O B X ≤ plainExcess O B X all := by
    cases all
    · exact min_le_left _ _
    exact min_le_right _ _
  refine he.trans ?_
  have hd := N.supplement_bound
  rw [← hr] at hd
  unfold plainExcess creditExt19 debtFour21 bonusFour21 creditFour21
  push_cast [Nat.cast_sub hd]
  linarith only [X.direct_bound (X.paidFour21 all),X.sharedCredit_exact,
    X.ext_saving19 X.paidGZD19 all,X.four_saving21 (X.paidExt19 all)]

end
end Tuza.NormalBlocks


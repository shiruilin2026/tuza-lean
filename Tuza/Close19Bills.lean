import Tuza.Close19Batch

/-! # Integrating the actual exterior tariff into the joint payment -/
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
theorem priced_solution19 (Y : C.ScarceTable) (hY : Y.normalized) (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditFour21 all + X.extBonus19 X.paidGZD19 all Y + 10 * (X.discounted (X.paidExt19 all)).card +
        5/4 * (X.fifthSites21 (X.paidFour21 all)).card ≤
       86 * (singleCount F : ℝ) + (X.directAfter (X.paidFour21 all) + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  rw [← X.four_discount21 (X.paidExt19 all)]
  have H := ((((X.share_registered h hi).asOpen19.asPriced Y).combine
    (X.ext_priced19 h X.paidGZD19 all Y) (X.ext_disjoint19 _ _)).combine
    ((X.four_registered21 h _).asOpen19.asPriced Y) (X.four_disjoint21 _)).direct_solution
    h hi ((X.priorExt19 all).trans subset_union_left) hY
    (union_subset (X.domainExt19 h hi all)
      ((X.four_sub21 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K
  have he : X.sharedCredit + (X.extCredit19 X.paidGZD19 all + X.extBonus19 X.paidGZD19 all Y) +
      X.fourCredit21 (X.paidExt19 all) = X.creditFour21 all + X.extBonus19 X.paidGZD19 all Y := by
    unfold creditFour21
    ring
  rw [show X.paidGZD19 ∪ X.extGroup19 X.paidGZD19 all = X.paidExt19 all from rfl,he] at H
  simpa only [paidFour21,withFour21,add_assoc] using H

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


variable (Y : C.ScarceTable) (hY : Y.normalized)

def pricedExcess19 (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (Y : C.ScarceTable) (all : Bool) : ℝ :=
  plainExcess O B X all - X.extBonus19 X.paidGZD19 all Y

include hY

theorem priced_bills19 :
    PaperBills G (B ∪ O) (pricedExcess19 O B X Y all) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.priced_solution19 N.optimal hi all Y hY P K
  rw [pricedExcess19,plainExcess,sub_right_comm]
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

theorem priced_integer19 {n : ℕ} (hc : pricedExcess19 O B X Y all ≤ 8 * ((n : ℝ) + 1)) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G + n := by
  by_cases hp : 0 < packingNumber G
  · have hs := (N.priced_bills19 hb hm hi X all Y hY).with_excess N.optimal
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

theorem priced_obstruction19 (hh : ¬Bound49 G) :
    128 * (deficit (triangles G) : ℝ) + 8 < pricedExcess19 O B X Y all := by
  by_contra! hc
  have := N.priced_integer19 hb hm hi X all Y hY (n := 16 * deficit (triangles G))
    (by push_cast; linarith only [hc])
  unfold Bound49 at hh
  omega


end
end Tuza.NormalBlocks


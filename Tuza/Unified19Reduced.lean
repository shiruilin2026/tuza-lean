import Tuza.Unified19Count
import Tuza.Unified21Reduction

/-! # Joint account after all available fallback reductions -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable [Nonempty V] (X : C.RegularIndex)

include h hi in
theorem reducedSolutionGZD19 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditGZD19 + 10 * (X.discounted X.paidGZD19).card ≤
       86 * (singleCount F : ℝ) + (X.reducedAfter21 X.paidGZD19 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  ((X.registeredGZ21 h hi).combine (X.fresh_registered19 h _) (X.fresh_disjoint19 _)).reduced_solution
    h hi (X.prior_included21.trans subset_union_left)  (union_subset (X.domainGZ21 h hi)
      ((X.fresh_sub19 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]

omit hr in
theorem reducedGZD19_bills :
    PaperBills G (B ∪ O) (X.reducedAfter21 X.paidGZD19 - (10 * (X.discounted X.paidGZD19).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
      15/2 * X.extraG21.card + 7 * X.extraZ21.card + 8 * (X.freshD19 X.fullMixed21).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.reducedSolutionGZD19 N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp,X.minCreditGZD19]

omit hr in
theorem reducedGZD19_criterion (hp : X.reducedAfter21 X.paidGZD19 ≤ 10 * (X.discounted X.paidGZD19).card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
      15/2 * X.extraG21.card + 7 * X.extraZ21.card + 8 * (X.freshD19 X.fullMixed21).card +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.reducedGZD19_bills hb hm X hi).mono (by linarith only [hp])

theorem reducedGZD19_count_estimate :
    640 * coveringNumber G + 512 * deficit (triangles G) + jointCreditGZD19 O B X ≤
      1568 * packingNumber G + X.unitsAfter21 X.paidGZD19 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(N.reducedGZD19_bills hb hm X hi).estimate,(X.units_bound21 X.paidGZD19).1]

theorem reducedGZD19_rounding (hc : X.unitsAfter21 X.paidGZD19 ≤ 31 + jointCreditGZD19 O B X) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.reducedGZD19_count_estimate hb hm X hi hr
  omega

theorem reducedGZD19_obstruction (h : ¬ Bound49 G) :
    32 + 512 * deficit (triangles G) + jointCreditGZD19 O B X ≤
      X.unitsAfter21 X.paidGZD19 := by
  have := N.reducedGZD19_count_estimate hb hm X hi hr
  unfold Bound49 at h
  omega

theorem reducedGZD19_funded (hc : X.unitsAfter21 X.paidGZD19 ≤ jointCreditGZD19 O B X) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold jointCreditGZD19 at ha
  push_cast [Nat.cast_sub hd] at ha
  apply N.reducedGZD19_criterion hb hm X hi
  linarith only [ha,(X.units_bound21 X.paidGZD19).1]

end NormalBlocks
end
end Tuza



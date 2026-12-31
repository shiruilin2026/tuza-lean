import Tuza.Unified21Reduction
import Tuza.Unified19Reduced

/-! # Joint G, Z and D′ estimate with fallback charges on survivors

All arbitrary choices of contact labels are fixed before the cut.
The fourfold integer account keeps the stronger individual fallback
units at every remaining site and charges zero at a newly served site.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V]

theorem all_prior21 : X.lateClients ⊆ X.paidGZD19 := X.prior_included21.trans subset_union_left

theorem remaining_units21 :
    X.unitsAfter21 X.paidGZD19 ≤ X.residualUnits :=
  X.smaller_units21 X.all_prior21

open MixedReceipts

def kCount21 :=
  (KRequest19.books (book X.requests21)).card +
    (KRequest19.books (book (X.freshOrder19 X.fullMixed21))).card

theorem kCredit21 :
    9/2 * X.gSites21.card + 15/2 * X.extraG21.card + 7 * X.extraZ21.card +
      8 * (X.freshD19 X.fullMixed21).card + 13/3 * X.kCount21 ≤ X.creditGZD19 := by
  let A := X.freshOrder19 X.fullMixed21
  have ho := (Nat.cast_le (α := ℝ)).mpr
    (X.mixed_external21.trans (MixedReceipts.outside_count X.requests21))
  rw [Nat.cast_add] at ho
  have hh : univ ⊆ MixedReceipts.outside A :=
    fun i hi => mem_filter.mpr ⟨hi,X.fresh_external19 _ i⟩
  have hn := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hh).trans
    (MixedReceipts.outside_count A))
  rw [card_univ,Fintype.card_coe,X.fresh_card19,Nat.cast_add] at hn
  rw [creditGZD19,creditGZ21,mixedCredit21,freshCredit19,kCount21,
    X.solo_card21,X.extra_cardZ21,X.cardG21,Nat.cast_add,Nat.cast_add]
  dsimp only [A] at hn
  linarith only [hn,ho,KRequest19.refund_lower (book X.requests21),
    KRequest19.refund_lower (book (X.freshOrder19 X.fullMixed21))]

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

theorem reducedGZD_bills21 :
    PaperBills G (B ∪ O) (X.reducedAfter21 X.paidGZD19 - (10 * (X.discounted X.paidGZD19).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.creditGZD19) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.reducedSolutionGZD19 N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

include hr

theorem reducedGZD_count21 :
    1920 * coveringNumber G + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X +
      52 * X.kCount21 ≤ 4704 * packingNumber G + 3 * X.unitsAfter21 X.paidGZD19 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(N.reducedGZD_bills21 hb hm hi X).estimate,
    (X.units_bound21 X.paidGZD19).1,X.kCredit21]

theorem reducedGZD_round21 (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤ 95 + 3 * jointCreditGZD19 O B X + 52 * X.kCount21) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.reducedGZD_count21 hb hm hi X hr
  omega

theorem reducedGZD_funded21 (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤ 3 * jointCreditGZD19 O B X + 52 * X.kCount21) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold jointCreditGZD19 at ha
  push_cast [Nat.cast_sub hd] at ha
  apply (N.reducedGZD_bills21 hb hm hi X).mono
  linarith only [ha,(X.units_bound21 X.paidGZD19).1,X.kCredit21]

end
end Tuza.NormalBlocks


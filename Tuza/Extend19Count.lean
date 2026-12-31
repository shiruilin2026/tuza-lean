import Tuza.Extend19Install

/-! # Integer criterion with optional exterior payments

All quantities in the final bound are in sixteenths. An exterior
transfer to a non-scarce recipient saves at least twenty units.
Each site without a cheap orientation requires at most twenty-eight.
-/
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


variable (all : Bool)

omit hr in
theorem exterior19_bills :
    PaperBills G (B ∪ O) (X.reducedAfter21 (X.paidExt19 all) - (10 * (X.discounted (X.paidExt19 all)).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
      15/2 * X.extraG21.card + 7 * X.extraZ21.card + 8 * (X.freshD19 X.fullMixed21).card + X.extCredit19 X.paidGZD19 all) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.solutionExt19 N.optimal hi all P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp,X.minCreditGZD19]

omit hr in
theorem exterior19_criterion (hp : X.reducedAfter21 (X.paidExt19 all) ≤ 10 * (X.discounted (X.paidExt19 all)).card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
      15/2 * X.extraG21.card + 7 * X.extraZ21.card + 8 * (X.freshD19 X.fullMixed21).card + X.extCredit19 X.paidGZD19 all +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.exterior19_bills hb hm X hi all).mono (by linarith only [hp])


def creditExt19 (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) (all : Bool) : ℕ :=
  (X.extSites19 X.paidGZD19 all).card + 19 * (X.extOutside19 X.paidGZD19 all).card +
  4 * (
  40 * (X.discounted (X.paidExt19 all)).card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
  16 * X.zSites19.card + 42 * X.dSites19.card + 18 * X.gSites21.card +
  30 * X.extraG21.card + 28 * X.extraZ21.card + 32 * (X.freshD19 X.fullMixed21).card +
  176 * (C.release.card + (inputless G O B).card - (supplement G (B ∪ O)).card))

def debtExt19 : ℕ :=
  4 * X.unitsAfter21 (X.paidExt19 all) + 29 * (X.extHard19 X.paidGZD19 all).card

theorem exterior19_count :
    2560 * coveringNumber G + 2048 * deficit (triangles G) + creditExt19 O B X all ≤
      6272 * packingNumber G + debtExt19 X all := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold creditExt19 debtExt19
  push_cast [Nat.cast_sub hd]
  linarith only [(N.exterior19_bills hb hm X hi all).estimate, X.ext_saving19 X.paidGZD19 all,
    (X.units_bound21 (X.paidExt19 all)).1]

theorem exterior19_obstruction (h : ¬ Bound49 G) :
    128 + 2048 * deficit (triangles G) + creditExt19 O B X all ≤ debtExt19 X all := by
  have := N.exterior19_count hb hm X hi hr all
  unfold Bound49 at h
  omega

theorem exterior19_rounding (hc : debtExt19 X all ≤ 127 + creditExt19 O B X all) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.exterior19_count hb hm X hi hr all
  omega

theorem exterior19_funded (hc : debtExt19 X all ≤ creditExt19 O B X all) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold creditExt19 debtExt19 at ha
  push_cast [Nat.cast_sub hd] at ha
  apply N.exterior19_criterion hb hm X hi all
  linarith only [ha,X.ext_saving19 X.paidGZD19 all,(X.units_bound21 (X.paidExt19 all)).1]

end NormalBlocks
end
end Tuza


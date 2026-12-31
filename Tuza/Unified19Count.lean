import Tuza.Unified19Install

/-! # Integer criterion for the joint G, Z, D' register -/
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
theorem jointGZD19_bills :
    PaperBills G (B ∪ O) (X.openClaimsGap X.paidGZD19 - (10 * (X.discounted X.paidGZD19).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
      15/2 * X.extraG21.card + 7 * X.extraZ21.card + 8 * (X.freshD19 X.fullMixed21).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.solutionGZD19 N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp,X.minCreditGZD19]

omit hr in
theorem jointGZD19_criterion (hp : X.openClaimsGap X.paidGZD19 ≤ 10 * (X.discounted X.paidGZD19).card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
      15/2 * X.extraG21.card + 7 * X.extraZ21.card + 8 * (X.freshD19 X.fullMixed21).card +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.jointGZD19_bills hb hm X hi).mono (by linarith only [hp])

def jointCreditGZD19 (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) : ℕ :=
  40 * (X.discounted X.paidGZD19).card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
  16 * X.zSites19.card + 42 * X.dSites19.card + 18 * X.gSites21.card +
  30 * X.extraG21.card + 28 * X.extraZ21.card + 32 * (X.freshD19 X.fullMixed21).card +
  176 * (C.release.card + (inputless G O B).card - (supplement G (B ∪ O)).card)

theorem jointGZD19_count_estimate :
    640 * coveringNumber G + 512 * deficit (triangles G) + jointCreditGZD19 O B X ≤
      1568 * packingNumber G + 120 * (X.openClaims X.paidGZD19).card := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(N.jointGZD19_bills hb hm X hi).estimate,(X.openClaims_bounds X.paidGZD19).2.2.2]

theorem jointGZD19_rounding (hc : 120 * (X.openClaims X.paidGZD19).card ≤ 31 + jointCreditGZD19 O B X) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.jointGZD19_count_estimate hb hm X hi hr
  omega

theorem jointGZD19_obstruction (h : ¬ Bound49 G) :
    32 + 512 * deficit (triangles G) + jointCreditGZD19 O B X ≤
      120 * (X.openClaims X.paidGZD19).card := by
  have := N.jointGZD19_count_estimate hb hm X hi hr
  unfold Bound49 at h
  omega

theorem jointGZD19_funded (hc : 120 * (X.openClaims X.paidGZD19).card ≤ jointCreditGZD19 O B X) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold jointCreditGZD19 at ha
  push_cast [Nat.cast_sub hd] at ha
  apply N.jointGZD19_criterion hb hm X hi
  linarith only [ha,(X.openClaims_bounds X.paidGZD19).2.2.2]

end NormalBlocks
end
end Tuza



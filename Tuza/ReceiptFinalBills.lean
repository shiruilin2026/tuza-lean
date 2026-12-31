import Tuza.ReceiptReduction

/-! # The joint local bills after repricing the outstanding contacts -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)


variable [Nonempty V]

include h hi

include P in
theorem reduced_solution (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        9/2 * X.gSites21.card + 10 * X.retainedSavings.card ≤
       86 * (singleCount F : ℝ) + (X.reducedGap + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 X.lateClients) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.late_unselected _ X.late_clients_sub]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 X.lateClients) (X.selectedRule L)
    (q := X.reducedCharge)
    (fun i hu => X.claim_expand h P K L (X.reduced_prices h hi K P L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 X.lateClients)
    (X.selectedRule L) (q := X.reducedCharge) (X.subAfter21 h hi _ X.late_clients_sub)
    (X.all_mixed h hi P K L) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.cardAfter21 h hi _ X.late_clients_sub,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19,X.cardG21] at hp
  simp only [Nat.cast_add] at hp
  have hh := X.reduced_balance
  unfold outstandingGap at hh
  unfold retainedSavings
  linarith only [hp,hh,X.openClaims_shortfall h hi _ X.late_clients_sub]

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
theorem repriced_bills :
    PaperBills G (B ∪ O) (X.reducedGap - (10 * X.retainedSavings.card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.reduced_solution N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

omit hr in
theorem repriced_criterion (hp : X.reducedGap ≤ 10 * X.retainedSavings.card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.repriced_bills hb hm X hi).mono (by linarith only [hp])

theorem repriced_count_estimate :
    640 * coveringNumber G + 512 * deficit (triangles G) + mixedCredit O B X ≤
      1568 * packingNumber G + X.residualUnits := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold mixedCredit
  push_cast [Nat.cast_sub hd]
  linarith only [(N.repriced_bills hb hm X hi).estimate,X.reduced_caps.2.2.1]

theorem repriced_rounding (hc : X.residualUnits ≤ 31 + mixedCredit O B X) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.repriced_count_estimate hb hm X hi hr
  omega

theorem repriced_obstruction (h : ¬ Bound49 G) :
    32 + 512 * deficit (triangles G) + mixedCredit O B X ≤
      X.residualUnits := by
  have := N.repriced_count_estimate hb hm X hi hr
  unfold Bound49 at h
  omega

theorem repriced_funded (hc : X.residualUnits ≤ mixedCredit O B X) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold mixedCredit at ha
  push_cast [Nat.cast_sub hd] at ha
  apply N.repriced_criterion hb hm X hi
  linarith only [ha,X.reduced_caps.2.2.1]

end NormalBlocks
end
end Tuza


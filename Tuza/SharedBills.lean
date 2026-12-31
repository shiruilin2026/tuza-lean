import Tuza.SharedBonus

/-! # Joint G, Z and D′ comparison at scale twelve -/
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
theorem shared_solution_GZD (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.sharedCredit + 10 * (X.discounted X.paidGZD19).card ≤
       86 * (singleCount F : ℝ) + (X.reducedAfter21 X.paidGZD19 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  (X.share_registered h hi).reduced_solution
    h hi (X.prior_included21.trans subset_union_left)  (union_subset (X.domainGZ21 h hi)
      ((X.fresh_sub19 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K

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

theorem shared_bills21 :
    PaperBills G (B ∪ O) (X.reducedAfter21 X.paidGZD19 - (10 * (X.discounted X.paidGZD19).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.sharedCredit) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_GZD N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

include hr

theorem shared_count21 :
    1920 * coveringNumber G + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X +
      X.jointBonus ≤ 4704 * packingNumber G + 3 * X.unitsAfter21 X.paidGZD19 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(N.shared_bills21 hb hm hi X).estimate,
    (X.units_bound21 X.paidGZD19).1,X.sharedCredit_exact]

theorem shared_round21 (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤ 95 + 3 * jointCreditGZD19 O B X + X.jointBonus) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.shared_count21 hb hm hi X hr
  omega

theorem shared_funded21 (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤ 3 * jointCreditGZD19 O B X + X.jointBonus) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold jointCreditGZD19 at ha
  push_cast [Nat.cast_sub hd] at ha
  apply (N.shared_bills21 hb hm hi X).mono
  linarith only [ha,(X.units_bound21 X.paidGZD19).1,X.sharedCredit_exact]

theorem shared_obstruction (h : ¬ Bound49 G) :
    96 + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X + X.jointBonus ≤
      3 * X.unitsAfter21 X.paidGZD19 := by
  have := N.shared_count21 hb hm hi X hr
  unfold Bound49 at h
  omega

end
end Tuza.NormalBlocks



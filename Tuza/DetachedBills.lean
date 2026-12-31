import Tuza.DetachedPrice

/-! # Joint inequality after separating the anchoring triangles -/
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
theorem detached_solution_GZD (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.sharedCredit + 10 * (X.discounted X.paidGZD19).card ≤
       86 * (singleCount F : ℝ) + (X.edgeAfter21 X.paidGZD19 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  (X.share_registered h hi).edge_solution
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

theorem detached_bills21 :
    PaperBills G (B ∪ O) (X.edgeAfter21 X.paidGZD19 - (10 * (X.discounted X.paidGZD19).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.sharedCredit) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.detached_solution_GZD N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

include hr

theorem detached_excess :
    PaperBills G (B ∪ O) ((3 * (X.edgeTotal X.paidGZD19 : ℝ) -
      3 * jointCreditGZD19 O B X - X.jointBonus)/12) := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (N.detached_bills21 hb hm hi X).mono
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(X.edge_bound21 X.paidGZD19).1,X.sharedCredit_exact]

theorem detached_strict (hp : 0 < packingNumber G) :
    1920 * coveringNumber G + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X +
      X.jointBonus + 1 ≤ 4704 * packingNumber G + 3 * X.edgeTotal X.paidGZD19 := by
  have hs := (N.detached_excess hb hm hi X hr).with_excess N.optimal
  rw [←max_add_add_left] at hs
  have hpos : 0 < 459/50 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  apply Nat.succ_le_of_lt
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [(max_le_iff.mp hs).1,hpos]

theorem detached_round_strict (hc : 3 * X.edgeTotal X.paidGZD19 ≤
    96 + 3 * jointCreditGZD19 O B X + X.jointBonus) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · have := N.detached_strict hb hm hi X hr hp
    omega
  have := thirteen_fifths_deficit G
  omega

theorem detached_obstruction_strict (h : ¬ Bound49 G) :
    97 + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X + X.jointBonus ≤
      3 * X.edgeTotal X.paidGZD19 := by
  unfold Bound49 at h
  have hp : 0 < packingNumber G := by have := thirteen_fifths_deficit G; omega
  have := N.detached_strict hb hm hi X hr hp
  omega

theorem detached_analytic
    (hc : 3 * (X.edgeTotal X.paidGZD19 : ℝ) ≤ 3 * jointCreditGZD19 O B X +
      X.jointBonus + 432/25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.detached_excess hb hm hi X hr).absorb N.optimal (by linarith only [hc])

theorem detached_funded (hc : 3 * X.edgeTotal X.paidGZD19 ≤ 3 * jointCreditGZD19 O B X + X.jointBonus) :
    PaperBills G (B ∪ O) 0 := by
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at ha
  exact (N.detached_excess hb hm hi X hr).mono (by linarith only [ha])

end
end Tuza.NormalBlocks


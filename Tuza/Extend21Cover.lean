import Tuza.Extend21Best

/-! # A joint bound with the additional four-contact recipients -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable (X : C.RegularIndex) (E : Finset (Edges V))

theorem four_discount21 : X.discounted (X.withFour21 E) = X.discounted E := by
  unfold discounted
  rw [X.otherAfter21,X.otherAfter21]
  ext i
  simp only [mem_inter,mem_filter,withFour21,mem_union]
  constructor
  · exact fun hi => ⟨⟨hi.1.1,fun h => hi.1.2 (.inl h)⟩,hi.2⟩
  rintro ⟨⟨ho,hn⟩,hd⟩
  refine ⟨⟨ho,fun h => ?_⟩,hd⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp (h.resolve_left hn)
  obtain rfl := X.entry.injective he
  exact (mem_sdiff.mp hd).2 (X.claim_costly_sub (mem_sdiff.mp (mem_filter.mp hj).1).1)

variable [Nonempty V] (all : Bool)

def paidFour21 := X.withFour21 (X.paidExt19 all)
def creditFour21 := X.sharedCredit + X.extCredit19 X.paidGZD19 all + X.fourCredit21 (X.paidExt19 all)

include h hi in
theorem four_solution21 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditFour21 all + 10 * (X.discounted (X.paidExt19 all)).card +
        5/4 * (X.fifthSites21 (X.paidFour21 all)).card ≤
       86 * (singleCount F : ℝ) + (X.bestAfter21 (X.paidFour21 all) + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  rw [← X.four_discount21 (X.paidExt19 all)]
  exact (((X.share_registered h hi).asOpen19.with_ext19 h all).combine
    (X.four_registered21 h _).asOpen19 (X.four_disjoint21 _)).best_solution
    h hi ((X.priorExt19 all).trans subset_union_left)
    (union_subset (X.domainExt19 h hi all)
      ((X.four_sub21 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K

def debtFour21 : ℕ :=
  12 * X.bestCount21 (X.paidFour21 all) + 87 * (X.extHard19 X.paidGZD19 all).card

def bonusFour21 : ℕ :=
  4 * X.jointBonus + 72 * (X.fourSites21 (X.paidExt19 all)).card +
    60 * (X.fifthSites21 (X.paidFour21 all)).card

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

theorem four_bills21 :
    PaperBills G (B ∪ O) (X.bestAfter21 (X.paidFour21 all) -
      (10 * (X.discounted (X.paidExt19 all)).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.creditFour21 all +
      5/4 * (X.fifthSites21 (X.paidFour21 all)).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.four_solution21 N.optimal hi all P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

include hr

open ColorPlan.RegularIndex

theorem four_excess21 :
    PaperBills G (B ∪ O) (((X.debtFour21 all : ℝ) - 3 * creditExt19 O B X all -
      X.bonusFour21 all)/48) := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (N.four_bills21 hb hm hi X all).mono
  unfold creditExt19 debtFour21 bonusFour21 creditFour21
  push_cast [Nat.cast_sub hd]
  linarith only [(X.best_bounds21 (X.paidFour21 all)).1,X.sharedCredit_exact,
    X.ext_saving19 X.paidGZD19 all,X.four_saving21 (X.paidExt19 all)]

theorem four_strict21 (hp : 0 < packingNumber G) :
    7680 * coveringNumber G + 6144 * deficit (triangles G) + 3 * creditExt19 O B X all +
      X.bonusFour21 all + 1 ≤ 18816 * packingNumber G + X.debtFour21 all := by
  have hs := (N.four_excess21 hb hm hi X hr all).with_excess N.optimal
  rw [←max_add_add_left] at hs
  have hpos : 0 < 459/50 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  apply Nat.succ_le_of_lt
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [(max_le_iff.mp hs).1,hpos]

theorem four_round21 (hc : X.debtFour21 all ≤
    384 + 3 * creditExt19 O B X all + X.bonusFour21 all) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · have := N.four_strict21 hb hm hi X hr all hp
    omega
  have := thirteen_fifths_deficit G
  omega

theorem four_obstruction21 (h : ¬ Bound49 G) :
    385 + 6144 * deficit (triangles G) + 3 * creditExt19 O B X all + X.bonusFour21 all ≤
      X.debtFour21 all := by
  unfold Bound49 at h
  have hp : 0 < packingNumber G := by have := thirteen_fifths_deficit G; omega
  have := N.four_strict21 hb hm hi X hr all hp
  omega

theorem four_analytic21
    (hc : (X.debtFour21 all : ℝ) ≤ 3 * creditExt19 O B X all +
      X.bonusFour21 all + 1728/25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.four_excess21 hb hm hi X hr all).absorb N.optimal (by linarith only [hc])

end
end Tuza.NormalBlocks

import Tuza.Unified21Receipts
import Tuza.Unified19Solution

/-! # Covering estimate with mixed short requests from all eligible G sites -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V] (P : X.Plans) (K : C.BlockKit)
open MixedReceipts

def unpaidMixed21 := X.openClaims X.mixedGroup21

theorem unpaid_sub21 : X.unpaidMixed21 ⊆ X.remainder21 :=
  fun _ hi => (X.mem_mixed21.mp (X.openClaims_after _ hi)).1

theorem unpaid_gap21 : X.openClaimsGap X.mixedGroup21 ≤ X.remainingDebt21 := by
  apply sum_le_sum_of_subset_of_nonneg X.unpaid_sub21
  intro i hi _
  have hr := (X.mem_residual21.mp (X.mem_remainder21.mp hi).1).1
  exact sub_nonneg.mpr (mem_filter.mp (X.page_pending_sub (mem_sdiff.mp hr).1)).2.2.2.le

include h hi P in
theorem mixed_solution21 :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.mixedCredit21 + 10 * (X.discounted X.mixedGroup21).card ≤
       86 * (singleCount F : ℝ) + (X.openClaimsGap X.mixedGroup21 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨U,A,hA⟩ := X.mixed_account21 h hi
  exact X.unified_solution h hi P K (y X.requests21) (book X.requests21)
    (fan_target X.requests21) X.mixedGroup21 X.mixed_sub21 A hA X.mixed_terms21 X.mixed_rate21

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
include N hb hm hi hr

theorem mixed_bonus21 :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
      X.mixedCredit21 + 10 * (X.discounted X.mixedGroup21).card ≤
    392 * (packingNumber G : ℝ) + X.openClaimsGap X.mixedGroup21 := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A, R, hA, hl, hw⟩ := X.mixed_solution21 N.optimal hi P K
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr, Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc, hw, hs]

theorem mixed_criterion21 (h :
    X.openClaimsGap X.mixedGroup21 ≤ (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
      X.mixedCredit21 + 10 * (X.discounted X.mixedGroup21).card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.mixed_bonus21 hb hm hi X hr]

/-- A sufficient test using only integer counts of the remaining sites. -/
theorem count_mixed_criterion21 (hs :
    120 * X.unpaidMixed21.card ≤ X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
      16 * X.zSites19.card + 42 * X.dSites19.card + 18 * X.gSites21.card +
      30 * X.extraG21.card + 40 * (X.discounted X.mixedGroup21).card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  refine N.mixed_criterion21 hb hm hi X hr ?_
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs'
  have hpos : 0 ≤ bonus G (B ∪ O) 21 11 :=
    le_trans (mul_nonneg (eta_pos _).le (Real.sqrt_nonneg _)) (le_max_left _ _)
  unfold ColorPlan.RegularIndex.unpaidMixed21 at hs'
  have hm := X.mixed_lower21
  rw [X.cardG21] at hm
  linarith only [hs',hpos,hm,(X.openClaims_bounds X.mixedGroup21).2.2.2]

theorem no_unpaid_mixed21 (hs : X.unpaidMixed21 = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.count_mixed_criterion21 hb hm hi X hr
  simp [hs]

end
end Tuza.NormalBlocks



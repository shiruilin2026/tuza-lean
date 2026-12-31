import Tuza.Unified19Fresh
import Tuza.Unified21Install

/-! # Installing the three selected classes in one joint account -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable [Nonempty V] (X : C.RegularIndex)

def paidGZD19 := X.fullMixed21 ∪ X.freshGroup19 X.fullMixed21
def creditGZD19 := X.creditGZ21 + X.freshCredit19 X.fullMixed21

theorem openGZD19 :
    i ∈ X.openClaims X.paidGZD19 ↔
      i ∈ X.openClaims X.fullMixed21 ∧ ¬Nonempty (X.MainD19 (X.entry i)) := by
  have hs (hm : i ∈ X.openClaims X.fullMixed21) :=
    (mem_filter.mp (X.openClaims_after X.fullMixed21 hm)).1
  constructor
  · intro hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    have ho : i ∈ X.openClaims X.fullMixed21 := by
      refine mem_sdiff.mpr ⟨hu,fun h₁ => hn ?_⟩
      rcases mem_union.mp h₁ with ha|ha
      · exact mem_union_left _ ha
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,
        mem_union_left _ (mem_filter.mp ha).2⟩)
    refine ⟨ho,fun hd => hn (mem_union_right _ (mem_filter.mpr ⟨hs ho,mem_union_right _ ?_⟩))⟩
    exact mem_image_of_mem X.entry (mem_filter.mpr ⟨ho,hd⟩)
  rintro ⟨hu,hn⟩
  obtain ⟨hu,hc⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨hu,fun he => ?_⟩
  rcases mem_union.mp he with he|he
  · exact hc (mem_union_left _ he)
  obtain ⟨hr,he⟩ := mem_filter.mp he
  rcases mem_union.mp he with he|he
  · exact hc (mem_union_right _ (mem_filter.mpr ⟨hr,he⟩))
  obtain ⟨j,hj,he⟩ := mem_image.mp he
  obtain rfl := X.entry.injective he
  exact hn (mem_filter.mp hj).2

theorem minCreditGZD19 :
    9/2 * X.gSites21.card + 15/2 * X.extraG21.card + 7 * X.extraZ21.card +
      8 * (X.freshD19 X.fullMixed21).card ≤ X.creditGZD19 :=
  add_le_add X.credit_lowerGZ21 (X.fresh_saving19 _)

include h hi in
theorem solutionGZD19 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditGZD19 + 10 * (X.discounted X.paidGZD19).card ≤
       86 * (singleCount F : ℝ) + (X.openClaimsGap X.paidGZD19 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  ((X.registeredGZ21 h hi).combine (X.fresh_registered19 h _) (X.fresh_disjoint19 _)).solution
    h hi (union_subset (X.domainGZ21 h hi)
      ((X.fresh_sub19 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K

end
end Tuza.ColorPlan.RegularIndex


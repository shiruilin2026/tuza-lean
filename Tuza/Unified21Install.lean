import Tuza.Unified21Union
import Tuza.Unified19Bills

/-! # A single installation for all selected G/Z and earlier D′ clients

The outside page charges are unchanged except where the new clients
replace them. The registration can be enlarged by any disjoint family
of funded nominations, using the same §18 register and the same
recipient prepayments. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable [Nonempty V] {I J : Type*} [Fintype I] [Fintype J]
    {δ : ℝ} {E : Finset (Edges V)}

include h hi in
theorem Registered21.solution (A : X.Registered21 E δ I J)
    (he : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card ≤
       86 * (singleCount F : ℝ) + (X.openClaimsGap E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L,U,q,n,hy,ha,hs,hn,hq⟩ := A
  exact X.unified_solution_full h hi P K Y L hy E he ha hs hn hq

open MixedReceipts
variable (X : C.RegularIndex)

def creditGZ21 : ℝ := X.mixedCredit21 + 7 * X.fanGroup21.card

theorem credit_lowerGZ21 :
    9/2 * X.gSites21.card + 15/2 * X.extraG21.card + 7 * X.extraZ21.card ≤ X.creditGZ21 := by
  rw [creditGZ21,X.extra_cardZ21,← X.cardG21]
  exact add_le_add X.mixed_lower21 le_rfl

include h hi

theorem domainGZ21 : X.fullMixed21 ⊆ X.pendingOutside19.image X.entry := by
  refine (X.full_sub21 h hi).trans (image_mono _ ?_)
  intro i hu
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hu
  refine mem_inter.mpr ⟨hi,?_⟩
  rw [X.otherSites19]
  exact mem_sdiff.mpr ⟨X.pending_smaller hi,hn⟩

abbrev MainY21 := ↥(fans X.requests21) ⊕ ↥(fans X.fanRequests21)
abbrev MainBook21 := ↥(rest X.requests21) ⊕ ↥(rest X.fanRequests21)

theorem registeredGZ21 :
    X.Registered21 X.fullMixed21 X.creditGZ21 X.MainY21 X.MainBook21 := by
  have G' : X.Registered21 X.mixedGroup21 X.mixedCredit21 (fans X.requests21) (rest X.requests21) := by
    obtain ⟨U,hA,hr⟩ := X.mixed_account21 h hi
    exact ⟨_,_,_,_,_,fan_target X.requests21,hA,hr,X.mixed_terms21,X.mixed_rate21⟩
  have Z' : X.Registered21 X.fanGroup21 (7 * X.fanGroup21.card)
      (fans X.fanRequests21) (rest X.fanRequests21) := by
    obtain ⟨U,hA,hr⟩ := X.fan_account21 h
    exact ⟨_,_,_,_,_,fan_target X.fanRequests21,hA,hr,
      by linarith only [Nat.cast_nonneg (α := ℝ) X.fanGroup21.card],X.fan_rate21⟩
  exact G'.combine Z' (X.fan_disjoint21 h hi)

theorem solutionGZ21 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditGZ21 + 10 * (X.discounted X.fullMixed21).card ≤
       86 * (singleCount F : ℝ) + (X.openClaimsGap X.fullMixed21 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  (X.registeredGZ21 h hi).solution h hi (X.domainGZ21 h hi) P K

end
end Tuza.ColorPlan.RegularIndex

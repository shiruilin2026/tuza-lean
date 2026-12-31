import Tuza.OrdinaryPolicy
import Tuza.WeightedGap

/-! # A budget that always works, before refining the weak sites -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit)

def noRequests : X.Orders := fun _ _ e => Requests.none C e

theorem no_incoming (P : X.Plans) (s) : X.avgIn P X.noRequests s = 0 := by
  simp [avgIn,fees,noRequests,Requests.none,Requests.fee]

def remaining := univ \ X.strong

theorem remaining_count : X.remaining.card + X.strong.card = singleCount F := by
  rw [remaining,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

theorem outside_count : X.outsideSites.card + X.sites.card = singleCount F := by
  rw [outsideSites,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]

include h hi

theorem affordable (P : X.Plans) :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight + (X.sites.card : ℝ)/4 + 44 * X.freeSites.card ≤
       86 * (singleCount F : ℝ) + 30 * X.outsideSites.card +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P X.noRequests h hi (X.ordinary_remainder h hi K _)
  obtain ⟨R,hR⟩ := X.strong_repair h hi P
  refine ⟨X.combined K X.noRequests h hi (X.ordinary_remainder h hi K _) w π σ,R,?_⟩
  have hc := congrArg (Nat.cast : ℕ → ℝ) X.outside_count
  rw [Nat.cast_add] at hc
  have hp := X.regular_ledger K P X.noRequests h hi
  simp only [X.no_incoming,sum_const_zero,add_zero] at hp
  linarith only [hw,hR,hc,hp,X.outside_bound h hi P]

/-- The auxiliary choices and both corrections are constructed here.
An extra 30 per site remains only for singles without an unused edge. -/
theorem before_weak :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
          14 * X.freeSites.card + 6 * X.closed.card ≤
       86 * (singleCount F : ℝ) + 30 * X.remaining.card +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA⟩ := X.affordable h hi K P
  refine ⟨A,R,?_⟩
  have hs : X.outsideSites.card = X.freeSites.card + X.closed.card + X.remaining.card := by
    have := X.outside_count
    have := X.remaining_count
    have := X.simple_count
    have := X.closed_count
    omega
  have hh := (Nat.cast_le (α := ℝ)).mpr
    (X.card_closed.trans (card_le_card C.closedStrong_subset))
  rw [hs,Nat.cast_add,Nat.cast_add] at hA
  linarith only [hh,hA]

end
end Tuza.ColorPlan.RegularIndex

import Tuza.RouteTotal
import Tuza.MoveSettlement

/-! # Combining ordinary designations with regular requests and fan savings -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

include h hi

theorem fixed_count :
    X.fixedCost + (∑ i ∈ X.further, X.routePrice i) =
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.routeGap := by
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card (X.grouped_remaining h hi))
  have h₂ : X.moveSites ⊆ X.otherSites := filter_subset _ _
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card h₂)
  rw [Nat.cast_add] at h₁ h₃
  simp only [fixedCost,routeGap,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold further
  change (X.otherSites.card : ℝ) + X.groupedFans.card = X.remaining.card at h₁
  linarith only [h₁,h₃]

include P in
theorem route_solution (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.routeGap + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.route_bill h hi P (p := X.routePrice)
    (fun i _ => X.authorize_price h hi P i)
  let Y : X.Extra := fun _ _ _ => A
  have D := X.send_rest h hi K ha
  have hY : X.outside P Y + X.totalOrders P Q ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.routeGap := by
    simp only [Y,outside,Fintype.expect_const,← sum_mul,P.law_total,one_mul]
    exact hp.trans_eq (X.fixed_count h hi)
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi D
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K Q h hi D w π σ,R,
    fun c _ he hc => mem_union_right _ (hr c _ he hc),?_⟩
  have hl := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold totalOrders Y at hY
  linarith only [h₁,h₂,h₃,hl,hR,hw,hY]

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

theorem route_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.routeGap := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hw⟩ := X.route_solution N.optimal hi P K
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  linarith only [hc,hw,hs]

theorem route_criterion (h : X.routeGap ≤ 14 * C.release.card +
    (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.route_estimate hb hm X hi hr]

end NormalBlocks
end
end Tuza

import Tuza.LocalScaled
import Tuza.LocalItems

/-! # The heads bill from all single corrections (§23)

For a fixed drawing of the auxiliary choices, the total count has at most
five terms per packing triangle. The routed prices give an unconditional
weight inequality with the explicit gap. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q L M : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) (P : X.Plans)
include h hi

/-- Any sitewise authorization with local heads purchases can be settled
without losing its bounded support after fixing the auxiliary choices. -/
theorem authorized_heads {p : Fin (singleCount F) → ℝ}
    (H : ∀ i ∈ X.further, X.LocalAuthorized P i (p i) d)
    (hb : X.fixedCost + ∑ i ∈ X.further, p i ≤ X.allowance) :
    ∃ L : X.Balanced K P, Cut.IntegerBill (max 17 (max 7 d)) (5 * packingNumber G)
      (fun x => L.rule.count true (Cut.color x)) := by
  obtain ⟨Y, a, Q, HA, D, hm, hl, hp⟩ := X.local_items h hi P K H
  obtain ⟨w, π, σ, L, heq⟩ := X.settle_items h hi K P Q HA D hm (hp.trans hb)
  refine ⟨L, ?_⟩
  rw [heq]
  have hh := X.itemized_local h hi K Q HA D hl w π σ
  rw [← add_mul] at hh
  norm_num at hh
  exact hh

theorem routed_heads
    (he : X.routeGap ≤ 14 * C.release.card + X.extraCredit + 6 * X.moveSites.card) :
    ∃ L : X.Balanced K P, Cut.IntegerBill 21 (5 * packingNumber G)
      (fun x => L.rule.count true (Cut.color x)) := by
  refine X.authorized_heads h hi K P (p := X.routePrice) (d := 21)
    (fun i _ => X.authorize_local h hi P i) ?_
  rw [X.fixed_count h hi]
  unfold allowance
  linarith only [he]

include P in
/-- The routed bill itself does not require any bound on the gap. -/
theorem route_solution_local :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.routeGap + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y, a, Q, H, D, hm, hl, hp⟩ := X.route_items h hi P K
  have hh := X.itemized_mean h hi K P Q H D
  obtain ⟨w, hw⟩ := X.favorable P fun w => 𝔼 π, 𝔼 σ, (X.itemized K Q h hi H D w π σ).weight
  rw [hh] at hw
  obtain ⟨π, _, hπ⟩ := exists_le_of_expect_le univ_nonempty hw
  obtain ⟨σ, _, hσ⟩ := exists_le_of_expect_le univ_nonempty hπ
  obtain ⟨R, hR⟩ := X.latent_repair h hi P
  refine ⟨X.itemized K Q h hi H D w π σ, R,
    fun c _ he hc => mem_union_right _ (hm w π σ c _ he hc), ?_, ?_⟩
  · have hx := X.itemized_local h hi K Q H D hl w π σ
    rw [← add_mul] at hx
    norm_num at hx
    exact hx
  have hr := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold totalOrders at hp
  linarith only [h₁, h₂, h₃, hr, hR, hσ, hp]

end
end Tuza.ColorPlan.RegularIndex

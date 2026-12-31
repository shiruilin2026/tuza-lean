import Tuza.LocalJointClaims
import Tuza.CareEstimate

/-! # Realizing itemized payments using a common register -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V))
variable (W : JointDraw V → GroupLaw V)
variable {E : Finset (Edges V)} {L M : GroupLaw V}

include h hi

theorem shared_solution_local {q : Fin (singleCount F) → ℝ}
    (hd : D ⊆ X.further.image X.entry)
    (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.LocalCarePages P K D W (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).fee : ℝ)) 19 (packingNumber G + 2 * D.card))
    (B : X.LocalJointClaims P K D W (∑ i ∈ X.outsiders D, q i)) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G)
        (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.balanceGap D q +
         p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,t,hA,ha,hr,hp⟩ := X.close_shared_local h hi P K D W (q := q) H B
  have hh' := hA.relax (le_refl _) (X.team_site_terms h hi D hd le_rfl le_rfl)
  have H := hh'.accounts X
  have hl := hh'.local_amount X
  have hY : X.totalCharge P (fun _ _ σ b c => t b σ c) + X.totalOrders P Q ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.balanceGap D q +
        p - 86 * D.card := by
    rw [C.tally_total]
    linarith only [hp,X.team_count h hi D q hd]
  have D' := X.pool_rest h hi K ha
  have hh := X.itemized_mean h hi K P Q H D'
  obtain ⟨w, hw⟩ := X.favorable P fun w => 𝔼 π, 𝔼 σ, (X.itemized K Q h hi H D' w π σ).weight
  rw [hh] at hw
  obtain ⟨π, _, hπ⟩ := exists_le_of_expect_le univ_nonempty hw
  obtain ⟨σ, _, hσ⟩ := exists_le_of_expect_le univ_nonempty hπ
  obtain ⟨R, hR⟩ := X.latent_repair h hi P
  refine ⟨X.itemized K Q h hi H D' w π σ, R,
    fun c _ he hc => mem_union_right _ (hr σ c _ he hc), ?_, ?_⟩
  · have hx := X.itemized_local h hi K Q H D' hl w π σ
    rw [← add_mul] at hx
    exact hx.relax (by omega) (by norm_num)
  have hr := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold totalOrders at hY
  linarith only [h₁, h₂, h₃, hr, hR, hσ, hY]


end
end Tuza.ColorPlan.RegularIndex


import Tuza.LocalPageBudget

/-! # Local charges for simultaneous payments and a fixed team -/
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

theorem page_items_local {q : Fin (singleCount F) → ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.LocalPageTeam P K D W p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalPageBill P D W i (q i) a m)
    (hn : n ≤ packingNumber G + 2 * D.card) (hm : m ≤ 2) :
    ∃ (Y : X.Extra) (u : X.Amount) (Q : X.Orders),
      X.Accounts Y u ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount u (max (max 7 a) d) (3 * packingNumber G) ∧
      X.totalCharge P u + X.totalOrders P Q ≤
        116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card +
          (∑ i ∈ X.outsiders D, (q i - 86)) + p - 86 * D.card := by
  obtain ⟨Y, u, Q, hY, hQ, hr, hl, hp⟩ := X.simultaneous_local_pages h hi P K D W H B
  refine ⟨Y, u, Q, hY, hQ, hr, fun w π σ => (hl w π σ).relax le_rfl
    (X.team_site_terms h hi D hd hn hm), ?_⟩
  have hc := X.pool_count h hi D hd
  simp only [poolGap, sum_sub_distrib] at hc ⊢
  linarith only [hp, hc]

theorem page_solution_local {q : Fin (singleCount F) → ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.LocalPageTeam P K D W p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalPageBill P D W i (q i) a m)
    (hn : n ≤ packingNumber G + 2 * D.card) (hm : m ≤ 2) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill (max (max 17 a) d) (5 * packingNumber G)
        (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.balanceGap D q +
         p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y, u, Q, H, D, hm, hl, hp⟩ := X.page_items_local h hi P K D W hd H B hn hm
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
    exact hx.relax (by omega) (by norm_num)
  have hr := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold balanceGap
  unfold totalOrders at hp
  linarith only [h₁, h₂, h₃, hr, hR, hσ, hp]


theorem team_solution_local {q : Fin (singleCount F) → ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.LocalTeam K P D L p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalContributes P D i (q i) a m)
    (hn : n ≤ packingNumber G + 2 * D.card) (hm : m ≤ 2) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill (max (max 17 a) d) (5 * packingNumber G)
        (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.balanceGap D q + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  X.page_solution_local h hi P K D _ (q := q) hd (X.page_team_constant P K D H)
    (fun i hs => X.page_constant_local P D _ (B i hs)) hn hm

include P in
theorem main_solution_local [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        X.extraCredit + 3 / 2 * X.fanMembers.card ≤
       86 * (singleCount F : ℝ) + (X.poolGap X.mainGroup + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨A, R, hA, hl, hp⟩ := X.team_solution_local h hi P K X.mainGroup
    (q := X.poolPrice X.mainGroup) X.main_sub (X.main_group_local h hi P K)
    (fun i _ => X.contribute_price_local h hi P X.mainGroup i) X.main_team_terms (by norm_num)
  refine ⟨A, R, hA, hl, ?_⟩
  rw [X.main_card, Nat.cast_add, Nat.cast_add] at hp
  unfold balanceGap at hp
  unfold poolGap
  linarith only [hp]

end
end Tuza.ColorPlan.RegularIndex

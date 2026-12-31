import Tuza.LocalPoolBudget
import Tuza.PoolEstimate

/-! # Local pooled bill including regular sites (§23)

Each new pool can supply its own delegation law, prices, number of terms
and support sizes. Outside the pool one may use the concrete split policies
or any family satisfying the same permission tests. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (D : Finset (Edges V)) (K : C.BlockKit)
variable {E : Finset (Edges V)} {L M : GroupLaw V}

include h hi

theorem pool_site_terms (hd : D ⊆ X.further.image X.entry)
    (hn : n ≤ 3 * D.card) (hm : m ≤ 3) :
    X.fixedTerms + (X.outsiders D).card * m + n ≤ 3 * packingNumber G := by
  classical
  have h₁ := card_sdiff_add_card_eq_card (X.grouped_remaining h hi)
  change X.otherSites.card + X.groupedFans.card = X.remaining.card at h₁
  have h₂ : X.moveSites ⊆ X.otherSites := filter_subset _ _
  have h₃ := card_sdiff_add_card_eq_card h₂
  change X.further.card + X.moveSites.card = X.otherSites.card at h₃
  have hh := X.outsiders_count D hd
  have := X.simple_count
  have := X.remaining_count
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have hs : singleCount F ≤ F.card := Nat.sub_le _ _
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (X.outsiders D).card))) hn).trans ?_
  unfold fixedTerms
  exact_mod_cast (show 2 * X.simple.card + 3 * X.groupedFans.card + 2 * X.moveSites.card +
      (X.outsiders D).card * 3 + 3 * D.card ≤ 3 * packingNumber G by omega)

theorem pool_items_local {q : Fin (singleCount F) → ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.LocalHeadGroup K P D L p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalContributes P D i (q i) a m)
    (hn : n ≤ 3 * D.card) (hm : m ≤ 3) :
    ∃ (Y : X.Extra) (u : X.Amount) (Q : X.Orders),
      X.Accounts Y u ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount u (max (max 7 a) d) (3 * packingNumber G) ∧
      X.totalCharge P u + X.totalOrders P Q ≤
        116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card +
          (∑ i ∈ X.outsiders D, (q i - 86)) + p - 86 * D.card := by
  obtain ⟨Y, u, Q, hY, hQ, hr, hl, hp⟩ := X.paid_pool_local h hi P D K H B
  refine ⟨Y, u, Q, hY, hQ, hr, fun w π σ => (hl w π σ).relax le_rfl
    (X.pool_site_terms h hi D hd hn hm), ?_⟩
  have hc := X.pool_count h hi D hd
  simp only [poolGap, sum_sub_distrib] at hc ⊢
  linarith only [hp, hc]

theorem pool_solution_flex {q : Fin (singleCount F) → ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.LocalHeadGroup K P D L p d n)
    (B : ∀ i ∈ X.outsiders D, X.LocalContributes P D i (q i) a m)
    (hn : n ≤ 3 * D.card) (hm : m ≤ 3) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill (max (max 17 a) d) (5 * packingNumber G)
        (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + ((∑ i ∈ X.outsiders D, (q i - 86)) +
         p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y, u, Q, H, D, hm, hl, hp⟩ := X.pool_items_local h hi P D K hd H B hn hm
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
  unfold totalOrders at hp
  linarith only [h₁, h₂, h₃, hr, hR, hσ, hp]

theorem pool_solution_local (hd : D ⊆ X.further.image X.entry)
    (H : X.LocalHeadGroup K P D L p d n) (hn : n ≤ 3 * D.card) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill (max 21 d) (5 * packingNumber G)
        (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.poolGap D + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  X.pool_solution_flex h hi P D K (q := X.poolPrice D) hd H
    (fun i _ => X.contribute_price_local h hi P D i) hn (by norm_num)

theorem pool_heads (hd : D ⊆ X.further.image X.entry) (H : X.LocalHeadGroup K P D L p d n)
    (hn : n ≤ 3 * D.card)
    (he : X.poolGap D + p - 86 * D.card ≤
      14 * C.release.card + X.extraCredit + 6 * X.moveSites.card) :
    ∃ A : X.Balanced K P, Cut.IntegerBill (max 21 d) (5 * packingNumber G)
      (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨Y, u, Q, HA, J, hm, hl, hp⟩ := X.pool_items_local h hi P D K
    (q := X.poolPrice D) hd H (fun i _ => X.contribute_price_local h hi P D i) hn (by norm_num)
  have hb : X.totalCharge P u + X.totalOrders P Q ≤ X.allowance := by
    unfold allowance
    unfold poolGap at he
    linarith only [hp, he]
  obtain ⟨w, π, σ, A, heq⟩ := X.settle_items h hi K P Q HA J hm hb
  refine ⟨A, ?_⟩
  rw [heq]
  have hh := X.itemized_local h hi K Q HA J hl w π σ
  rw [← add_mul] at hh
  exact hh.relax (by omega) (by norm_num)

include P in
theorem book_solution_local (long : Edges V → Sym2 V)
    (H : ∀ S ∈ D, C.AtY S (long S)) (J : C.KLabels E)
    (hd : D ∪ E ⊆ X.further.image X.entry) (dis : Disjoint D E) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        X.extraCredit + 3/2 * D.card ≤
       86 * (singleCount F : ℝ) + (X.poolGap (D ∪ E) + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  have hg := X.book_group_local h hi P K long H J
  have hn : (D.card : ℝ) + 2 * E.card ≤ 3 * (D ∪ E).card := by
    rw [card_union_of_disjoint dis, Nat.cast_add]
    linarith only [Nat.cast_nonneg (α := ℝ) D.card, Nat.cast_nonneg (α := ℝ) E.card]
  obtain ⟨A, R, hA, hl, hp⟩ := X.pool_solution_local h hi P _ K hd hg hn
  refine ⟨A, R, hA, hl, ?_⟩
  rw [card_union_of_disjoint dis, Nat.cast_add] at hp
  linarith only [hp]

end
end Tuza.ColorPlan.RegularIndex

import Tuza.LocalScarceTeam
import Tuza.LocalPoolEstimate
import Tuza.TeamEstimate

/-! # Reserving room for the standalone scarce register

At most two terms per repeated fan suffice, since the red payment is
shared by at least two members. This allows up to a whole packing
number of additional terms for the scarce purchases and register. -/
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
def fixedTeamTerms : ℝ :=
  2 * X.simple.card + 2 * X.groupedFans.card + 2 * X.moveSites.card

include h hi

theorem grouped_two_local :
    X.LocalPay X.groupedFans (86 * X.groupedFans.card) 7 (2 * X.groupedFans.card) := by
  rw [X.grouped_count h, Nat.cast_sum, mul_sum, mul_sum]
  apply X.pay_local_many
  intro r hr
  have hn := (mem_filter.mp hr).2
  have HH (i) (hI : i ∈ X.fanClass r) := X.in_class.mp hI
  let L (i) := if hI : i ∈ X.fanClass r then (HH i hI).choose else r
  have hv := X.repeated_local h hi (r := r) L
    (fun i hI => by simpa [L, hI] using (HH i hI).choose_spec) hn
  exact hv.weaken le_rfl (by decide)
    (by linarith only [show (2:ℝ) ≤ (X.fanClass r).card by exact_mod_cast hn])

theorem fixed_team_items :
    ∃ A u, X.FixedPay A ∧ (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    Cut.Counts 7 X.fixedTeamTerms
      (A true) u ∧
    72 * (𝔼 c, u c) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤ X.fixedCost := by
  obtain ⟨A, u, ha, hl, hp⟩ := (X.simple_local h hi).union (X.grouped_two_local h hi)
  refine ⟨fun b c => A b c ∪ X.movePay c, _, ?_,
    fun c _ hr hc => mem_union_right _ (X.move_buys c hr hc), hl.union X.move_local, ?_⟩
  · intro K b σ c i hI hnot T e k I hd hn hdis
    by_cases hm : i ∈ X.moveSites
    · exact X.move_hits h hi K b σ c hm I hn (hdis.mono_right subset_union_right)
    have hu : i ∈ X.simple ∪ X.groupedFans := by
      by_cases hs : i ∈ X.strong
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, (mem_sdiff.mp hI).2⟩)
      apply mem_union_right
      by_contra hgr
      exact hnot (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hs⟩, hgr⟩, hm⟩)
    exact ha K b σ c i hu T e k I hd hn (hdis.mono_right subset_union_left)
  have hh : (𝔼 c, ((A false c ∪ X.movePay c).card : ℝ)) ≤
      (𝔼 c, ((A false c).card : ℝ)) + 𝔼 c, ((X.movePay c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  rw [expect_add_distrib]
  unfold fixedCost
  linarith only [hp, X.move_cost, hh]

theorem team_site_terms (hd : D ⊆ X.further.image X.entry)
    (hn : n ≤ packingNumber G + 2 * D.card) (hm : m ≤ 2) :
    X.fixedTeamTerms + (X.outsiders D).card * m + n ≤ 3 * packingNumber G := by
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
  unfold fixedTeamTerms
  exact_mod_cast (show 2 * X.simple.card + 2 * X.groupedFans.card + 2 * X.moveSites.card +
      (X.outsiders D).card * 2 + (packingNumber G + 2 * D.card) ≤ 3 * packingNumber G by omega)


omit h hi in
theorem main_team_terms :
    (X.fanMembers.card : ℝ) + (packingNumber G + 2 * X.shortMembers.card) ≤
      packingNumber G + 2 * (X.mainGroup.card : ℝ) := by
  rw [X.main_card, Nat.cast_add, Nat.cast_add]
  linarith only [Nat.cast_nonneg (α := ℝ) X.fanMembers.card,
    Nat.cast_nonneg (α := ℝ) C.scarceSites.card]

end
end Tuza.ColorPlan.RegularIndex

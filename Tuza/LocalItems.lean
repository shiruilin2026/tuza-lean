import Tuza.LocalRoute
import Tuza.Itemized
import Tuza.RouteEstimate

/-! # A local itemized heads bill at the routed prices (§23)

All outside purchases are combined as actual sets. Their integer count
retains separate terms, at most three per outside site. The same count
is used when fixing the split draw. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q L M : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable (P : X.Plans)

theorem move_local : Cut.Counts 2 (2 * X.moveSites.card) X.movePay
    (fun c => (X.movePay c).card) := by
  have hl : (univ.image X.moveLong).card ≤ X.moveSites.card :=
    card_image_le.trans (by rw [card_univ, Fintype.card_coe])
  have hr : X.moveReds.card ≤ X.moveSites.card :=
    card_image_le.trans (by rw [card_univ, Fintype.card_coe])
  have hc : (((∅ : Edges V).card + (∅ : Edges V).card +
      (univ.image X.moveLong).card + X.moveReds.card : ℕ) : ℝ) ≤ 2 * X.moveSites.card := by
    exact_mod_cast (show (∅ : Edges V).card + (∅ : Edges V).card +
      (univ.image X.moveLong).card + X.moveReds.card ≤ 2 * X.moveSites.card by rw [card_empty]; omega)
  have hu : Cut.prune G ∅ = ∅ := by ext; simp
  refine ⟨fun _ => le_rfl, ?_⟩
  have hd := Cut.cost_integer hc G
  unfold Cut.cost at hd
  simpa only [ Cut.purchase, movePay, sdiff_empty, hu,
    show ∀ c, Cut.select G c ∅ true = ∅ by intro c; simp [Cut.select, hu],
    union_empty, empty_union] using hd

include h hi

theorem fixed_items :
    ∃ A u, X.FixedPay A ∧ (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    Cut.Counts 7 (2 * X.simple.card + 3 * X.groupedFans.card + 2 * X.moveSites.card)
      (A true) u ∧
    72 * (𝔼 c, u c) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤ X.fixedCost := by
  obtain ⟨A, u, ha, hl, hp⟩ := (X.simple_local h hi).union (X.grouped_local h hi)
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

theorem site_terms :
    2 * (X.simple.card : ℝ) + 3 * X.groupedFans.card + 2 * X.moveSites.card +
      X.further.card ≤ 3 * packingNumber G := by
  classical
  have h₁ := card_sdiff_add_card_eq_card (X.grouped_remaining h hi)
  change X.otherSites.card + X.groupedFans.card = X.remaining.card at h₁
  have h₂ : X.moveSites ⊆ X.otherSites := filter_subset _ _
  have h₃ := card_sdiff_add_card_eq_card h₂
  change X.further.card + X.moveSites.card = X.otherSites.card at h₃
  have := X.simple_count
  have := X.remaining_count
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have hn : singleCount F ≤ F.card := Nat.sub_le _ _
  exact_mod_cast (show 2 * X.simple.card + 3 * X.groupedFans.card + 2 * X.moveSites.card +
    X.further.card ≤ 3 * packingNumber G by omega)

/-- Local direct and split payments, with any prices admitting local
authorization at the sites left after the fixed classes. -/
theorem local_items (K : C.BlockKit) {p : Fin (singleCount F) → ℝ}
    (H : ∀ i ∈ X.further, X.LocalAuthorized P i (p i) d) :
    ∃ (Y : X.Extra) (a : X.Amount) (Q : X.Orders),
      X.Accounts Y a ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount a (max 7 d) (3 * packingNumber G) ∧
      X.totalCharge P a + X.totalOrders P Q ≤ X.fixedCost + ∑ i ∈ X.further, p i := by
  classical
  obtain ⟨A, u, ha, hr, hl, hp⟩ := X.fixed_items h hi
  unfold LocalAuthorized at H
  let _ : Nonempty X.Orders := ⟨X.noRequests⟩
  choose! Q B hb hA hloc using H
  let R := X.combineOrders (fun i : X.further => Q i)
  have hh := X.combineOrders_price P (fun i : X.further => Q i)
  rw [sum_coe_sort X.further (fun i => X.totalOrders P (Q i))] at hh
  have hq : (𝔼 s, ∑ i ∈ X.further, (72 * (𝔼 c, ((B i true s c).card : ℝ)) +
      44 * 𝔼 c, ((B i false s c).card : ℝ))) ≤
      (∑ i ∈ X.further, p i) - X.totalOrders P R := by
    rw [expect_sum_comm, le_sub_iff_add_le']
    refine (add_le_add hh le_rfl).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [← split_expectation]; exact hb i hi
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty hq
  let M := combine X.further B
  let Y : X.Extra := fun _ _ _ b c => A b c ∪ M b s c
  let v (b : Bool) (c : V → Bool) := ∑ i ∈ X.further, ((B i b s c).card : ℝ)
  let a : X.Amount := fun _ _ _ b c =>
    (if b then u c else ((A false c).card : ℝ)) + v b c
  have hu := hl.union (Cut.Counts.purchases X.further (fun i => B i true s)
    (fun i hi => hloc i hi s))
  refine ⟨Y, a, R, ?_, X.send_rest h hi K (X.send_split h ha hA s),
    fun _ _ _ c _ he hc => mem_union_left _ (hr c _ he hc),
    fun _ _ _ => hu.terms.relax le_rfl (X.site_terms h hi), ?_⟩
  · intro w π σ b c
    cases b
    · change ((A false c ∪ M false s c).card : ℝ) ≤ (A false c).card + v false c
      have hL := (Nat.cast_le (α := ℝ)).mpr (card_union_le (A false c) (M false s c))
      rw [Nat.cast_add] at hL
      refine hL.trans (add_le_add le_rfl ?_)
      unfold v
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    exact hu.upper c
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← expect_sum_comm, ← expect_sum_comm] at hs
  simp only [a, totalCharge, Fintype.expect_const, ← sum_mul, P.law_total, one_mul, ↓reduceIte,
    Bool.false_eq_true, expect_add_distrib]
  unfold v
  linarith only [hs, hp]

theorem route_items (K : C.BlockKit) :
    ∃ (Y : X.Extra) (a : X.Amount) (Q : X.Orders),
      X.Accounts Y a ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount a 21 (3 * packingNumber G) ∧
      X.totalCharge P a + X.totalOrders P Q ≤
        116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.routeGap := by
  rw [← X.fixed_count h hi]
  exact X.local_items h hi P K (p := X.routePrice) (fun i _ => X.authorize_local h hi P i)

end
end Tuza.ColorPlan.RegularIndex

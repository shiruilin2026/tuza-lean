import Tuza.PageTeam
import Tuza.LocalPageOrdinary

/-! # Local charges for simultaneous orders and page draws for the scarce, K and Y groups -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


include h hi

theorem page_scarce_local (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    ∃ A : Order V → C.MarkBuy,
      (∀ π, C.MarkBound (A π) (fun b σ c => (A π b σ c).card) 19 (packingNumber G)) ∧
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) +
        X.totalOrders P (Y.orders X Y.freeTests h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ Y.freeTests) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e, p, k} ∧
          X.priorityRule D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X Y.freeTests h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ Y.freeTests) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨H, T, hl, hH, hT, hcost⟩ := Y.deploy h hi L M ∅ X P hd Y.freeTests K Y.free_subset
  refine ⟨byOrder H T, fun π => ⟨fun _ _ _ => le_rfl, fun _ => hl π⟩, ?_, ?_,
    fun _ σ c a => hT a σ c⟩
  · have hc := sum_le_sum (s := univ) fun i _ => Y.charges h hi L M ∅ X P Y.freeTests i
    rw [sum_add_distrib, sum_add_distrib] at hc
    have ho := X.combineOrders_price P (Y.notices X Y.freeTests · h.feasible)
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget, mul_comm]
    have hz := Y.free_zero
    rw [avg_order]
    unfold ScarceTable.orders
    unfold ScarceTable.revenue at hz
    linarith only [hc, ho, hcost, Y.cost_K L M ∅ Y.freeTests, hz, he]
  intro π σ c a W e k I hnd hn ha
  obtain ⟨rfl, hk, U, p, hu, J, rfl, hU, ho⟩ :=
    Y.head_boundary h hi L M ∅ X P Y.freeTests (π := π) (fun j => hH j π σ c) a I hn ha
  refine ⟨U, p, hu, J, rfl, X.order_rule h hi P L M Y a J hnd hk ho, hU, ?_,
    fun ρ => Y.no_referral h hi L M ∅ X P Y.freeTests a ρ J ho⟩
  rintro z rfl w
  exact Y.order_regular h hi L M ∅ X P Y.freeTests a J ho w

theorem page_pair_local (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.LocalPageTeam P K (C.scarceSites ∪ D) (X.combinedRule L)
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card)
      19 (packingNumber G + 2 * D.card) := by
  obtain ⟨Y⟩ := C.scarceTable h hi
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A, hl, hp, hh, ht⟩ := X.page_scarce_local h hi P K L M Y hd
  obtain ⟨B, U, u, hu, hcost, hB⟩ :=
    L.pool_settles_local h hi M (Y.enlarged L M ∅ Y.freeTests) K X P
  let Q := Y.orders X Y.freeTests h.feasible
  let a (π : Order V) := (markBill (C := C) (A π) : ℝ) + X.totalOrders P Q
  let b (ρ : PageDraw V) := C.tallyWeight (u ρ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2, ?_, ?_⟩
  · rw [expect_add_distrib, mean_first a, mean_second b]
    unfold a
    rw [expect_add_distrib, Fintype.expect_const]
    exact (add_le_add le_rfl hcost).trans hp
  rintro ⟨π, ρ⟩
  let R (b : Bool) := if b then Q else U ρ
  refine ⟨_, X.combineOrders R, _, (hl π).union (hu ρ), ?_, ?_⟩
  · rw [C.tally_add, C.tally_exact]
    change _ ≤ a π + b ρ
    unfold a b R
    linarith only [X.paired_price P Q (U ρ)]
  intro coin σ c S hs T e k I hd' hn hdis
  have ha := hdis.mono_right subset_union_left
  have hb := hdis.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · let i : C.scarceSites := ⟨S, hs⟩
    cases coin
    · exact False.elim (ht π σ c i T e k I hd' hn ha)
    obtain ⟨V', f, hu, J, rfl, hRule, hnd, hq, href⟩ := hh π σ c i T e k I hd' hn ha
    refine ⟨rfl, V', f, k, J, rfl, .inl hRule, ?_, hnd, fun z he w =>
      X.combineOrders_sub R true w z f true (hq z he w)⟩
    intro hu'
    exact href ρ (hB ρ true σ c V' ((mem_union.mp hu').resolve_left hu) _ _ _
      (partner J h.feasible) hn hb).1
  obtain ⟨hr, hq⟩ := hB ρ coin σ c S hs T e k I hn hb
  obtain ⟨_, he, hcoin, ⟨m, j, E, hj⟩, hnot, V', f, r, J, hT⟩ := id hr
  subst T coin e
  have hx : shortLaw C S (L.long S) f r := ⟨_, _, _, _, _, E, hnot⟩
  have hnd := short_required h hi J hx
  refine ⟨rfl, V', f, r, J, rfl, .inr ⟨hs, hx, j, E.book, E.spoke, hj⟩, ?_, hnd, ?_⟩
  · intro hu
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨W, p, _, J', heq, _, _, _, href⟩ :=
        hh π σ c ⟨V', hu⟩ _ _ _ (partner J h.feasible) hnd hn ha
      obtain ⟨h₁, h₂⟩ := reverse_edges J J' heq h
      rw [h₁] at J' href
      have heq' : S = W := by
        have H := J'
        exact singleton_injective (h.feasible.owner J.left H.right
          (show L.long S ∈ support {S} by simpa using J.first) (by simpa using H.second))
      rw [← heq'] at href
      exact href ρ hr
    have hu' := (hB ρ true σ c V' hu _ _ _ (partner J h.feasible) hn hb).1
    exact L.no_conflict h M _ hr hu' J
  intro z hz w
  subst V'
  exact X.combineOrders_sub R false w z f true (hq z f r J rfl w)

theorem main_pages_local [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K X.mainGroup (X.allRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
  obtain ⟨long, H⟩ := X.choose_Y
  have A := X.head_team_local P K (X.fan_group_local h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  obtain ⟨q, hq, hA⟩ := X.page_pair_local h hi P K L X.short_external
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w, ?_, ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add le_rfl hq
  intro w
  refine X.union_team_local h P K A (hA w) ?_
  rintro S T e f r J B (⟨_, hp, _⟩|⟨_, hk, _⟩)
  · exact main_cross J B (.inl hp) h hi
  exact main_cross J B (.inr hk) h hi

end
end Tuza.ColorPlan.RegularIndex

import Tuza.ContractFee
import Tuza.LightShared

/-! # Shared payment of light, conditional and mixed tickets together with §20 -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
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


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

include h hi

theorem net_scarce (hY : Y.normalized) (H : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    ∃ A : Order V → C.MarkBuy,
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) +
        X.totalOrders P (Y.orders X Y.freeTests h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ Y.freeTests) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card +
            (∑ i ∈ U', ((R' i).netFee : ℝ)) ∧
      (∀ π, Honors K (A π) (X.claimList U' R')) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X Y.freeTests h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ Y.freeTests) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨B,hB⟩ := Y.external_tail h hi L M ∅ X P Y.freeTests K hd hY Y.free_subset
  obtain ⟨A,H',hr,hl⟩ := X.stub_sheet h B.batch U' R' H ho
  let Z : Order V → C.MarkBuy := fun _ _ _ _ => ∅
  refine ⟨B.batch.shared h A A.plain Z,?_,?_,?_,?_⟩
  · have hb := B.light_billed A Z hl H'
    have hz : (𝔼 π, markBill (C := C) (Z π)) = 0 := by simp [Z,markBill]
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    have hs : (∑ j : X.Stubs U' R', (A.row (.inl j)).role.rate) = ∑ i ∈ U', (R' i).fee := by
      simp_rw [hr]
      exact X.stub_fee U' R'
    have hs' : (∑ j : X.Stubs U' R', if (A.row (.inl j)).role = .light then (1:ℚ) else 0) =
        ∑ i ∈ U', (R' i).lightCount := by
      simp_rw [hr]
      rw [← sum_coe_sort U' (fun i => (R' i).lightCount)]
      exact Fintype.sum_sigma _
    rw [hz,he,hs,hs',Y.free_zero] at hb
    have ha : (𝔼 π, (markBill (C := C) (B.batch.shared h A A.plain Z π) : ℝ)) =
        ((𝔼 π, markBill (C := C) (B.batch.shared h A A.plain Z π) : ℚ) : ℝ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [ha]
    unfold TicketSite.netFee
    push_cast at hb ⊢
    rw [sum_sub_distrib,← mul_sum]
    linarith only [hb]
  · intro π b σ c T hh hn hd
    rcases hh with ⟨rfl,a,e,k,I,hb⟩|⟨i,hi,j,rfl,hj⟩
    · exact hB.hit A A.plain Z π σ c a I hb hn hd
    let u : X.Stubs U' R' := ⟨⟨i,hi⟩,j⟩
    have he : A.row (.inl u) = (R' i).request j := hr u
    rw [← he] at hd hj
    exact A.requested h _ A.plain (Z π) σ hj (H'.none_alone h.feasible _)
      (hd.mono_right subset_union_left)
  · intro π σ c a W e k I hnd hn ha
    obtain ⟨rfl,hk,U,p,hu,J,rfl,hU,ho⟩ :=
      Y.head_boundary h hi L M ∅ X P Y.freeTests (π := π)
        (fun j _ _ _ H hn hm => B.batch.shared_head h A A.plain Z hl π σ c j H hn hm) a I hn ha
    refine ⟨U,p,hu,J,rfl,X.order_rule h hi P L M Y a J hnd hk ho,hU,?_,
      fun ρ => Y.no_referral h hi L M ∅ X P Y.freeTests a ρ J ho⟩
    rintro z rfl w
    exact Y.order_regular h hi L M ∅ X P Y.freeTests a J ho w
  intro π σ c a W e k I hnd hn ha
  exact B.batch.shared_tail h A A.plain Z π σ c a I hnd hn ha

end
end Tuza.ColorPlan.RegularIndex


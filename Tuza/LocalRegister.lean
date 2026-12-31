import Tuza.CareJoined
import Tuza.LocalPageSelection

/-! # A local bill for the common register used by §§18 and 20 -/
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

theorem care_scarce_local (hY : Y.normalized) (H : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    ∃ A : Order V → C.MarkBuy,
      (∀ π, C.MarkBound (A π) (fun b σ c => (A π b σ c).card) 19 (packingNumber G)) ∧
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) +
        X.totalOrders P (Y.orders X Y.freeTests h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ Y.freeTests) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card +
            (∑ i ∈ U', ((R' i).fee : ℝ)) ∧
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
  refine ⟨B.batch.shared h A A.plain Z,?_,?_,?_,?_,?_⟩
  · intro π
    refine ⟨fun _ _ _ => le_rfl, fun σ => ?_⟩
    have hlc := B.batch.heads_with_register h (A.register h.feasible A.plain) π
    let R := A.register h.feasible A.plain
    have empty (c : V → Bool) : R.insertSpokes c = ∅ := by
      have hs : R.remove c ⊆ ∅ := A.removable h A.plain (H'.ready (Z π) σ c)
      have hzero := R.remove_card h (A.unique h.feasible A.plain H'.separate) c
      rw [subset_empty.mp hs,card_empty,Nat.cast_zero] at hzero
      apply card_eq_zero.mp
      exact Nat.eq_zero_of_le_zero (by
        apply (Nat.cast_le (α := ℚ)).mp
        rw [Nat.cast_zero]
        linarith only [hzero,R.insert_card h c])
    change Cut.IntegerBill _ _ (fun x => ((R.substitute ∅ (Cut.color x) ∪
      B.batch.heads π (Cut.color x)).card : ℝ))
    change Cut.IntegerBill _ _ (fun x => ((B.batch.heads π (Cut.color x) ∪
      R.edges true (Cut.color x)).card : ℝ)) at hlc
    simpa only [empty,
      Register.substitute,empty_sdiff,empty_union,union_comm] using hlc
  · have hb := B.budget A A.plain Z hl H'.separate (fun π => H'.ready (Z π))
    have hz : (𝔼 π, markBill (C := C) (Z π)) = 0 := by simp [Z,markBill]
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    have hs : (∑ j : X.Stubs U' R', (A.row (.inl j)).role.rate) = ∑ i ∈ U', (R' i).fee := by
      simp_rw [hr]
      exact X.stub_fee U' R'
    rw [H'.zero h.feasible,hz,he,hs,Y.free_zero] at hb
    have h₀ := (Rat.cast_le (K := ℝ)).mpr (A.register h.feasible A.plain).allowance_nonneg
    rw [Rat.cast_zero] at h₀
    have ha : (𝔼 π, (markBill (C := C) (B.batch.shared h A A.plain Z π) : ℝ)) =
        ((𝔼 π, markBill (C := C) (B.batch.shared h A A.plain Z π) : ℚ) : ℝ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [ha]
    push_cast at hb
    linarith only [hb,h₀]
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


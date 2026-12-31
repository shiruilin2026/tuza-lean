import Tuza.PageHalf

/-! # Retaining the order while paying for all §20 singles -/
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


def byOrder (H : ColorPlan.Purchase V) (B : C.TailRule) (π : Order V) : C.MarkBuy :=
  fun b σ c => if b then H π c else B c σ

theorem avg_order (H : ColorPlan.Purchase V) (B : C.TailRule) :
    (𝔼 π, (markBill (C := C) (byOrder H B π) : ℝ)) =
    ((72 * (𝔼 π, 𝔼 c, ((H π c).card : ℚ)) +
      44 * (𝔼 c, 𝔼 σ, ((B c σ).card : ℚ)) : ℚ) : ℝ) := by
  simp only [byOrder,markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,
    Rat.cast_add,Rat.cast_mul,expect_add_distrib,← mul_expect]
  simp [Fintype.expect_eq_sum_div_card]

include h hi

theorem page_scarce (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    ∃ A : Order V → C.MarkBuy,
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) +
        X.totalOrders P (Y.orders X Y.freeTests h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ Y.freeTests) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X Y.freeTests h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ Y.freeTests) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨H,T,_,hH,hT,hcost⟩ := Y.deploy h hi L M ∅ X P hd Y.freeTests K Y.free_subset
  refine ⟨byOrder H T,?_,?_,fun _ σ c a => hT a σ c⟩
  · have hc := sum_le_sum (s := univ) fun i _ => Y.charges h hi L M ∅ X P Y.freeTests i
    rw [sum_add_distrib,sum_add_distrib] at hc
    have ho := X.combineOrders_price P (Y.notices X Y.freeTests · h.feasible)
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    have hz := Y.free_zero
    rw [avg_order]
    unfold ScarceTable.orders
    unfold ScarceTable.revenue at hz
    linarith only [hc,ho,hcost,Y.cost_K L M ∅ Y.freeTests,hz,he]
  intro π σ c a W e k I hnd hn ha
  obtain ⟨rfl,hk,U,p,hu,J,rfl,hU,ho⟩ :=
    Y.head_boundary h hi L M ∅ X P Y.freeTests (π := π) (fun j => hH j π σ c) a I hn ha
  refine ⟨U,p,hu,J,rfl,X.order_rule h hi P L M Y a J hnd hk ho,hU,?_,
    fun ρ => Y.no_referral h hi L M ∅ X P Y.freeTests a ρ J ho⟩
  rintro z rfl w
  exact Y.order_regular h hi L M ∅ X P Y.freeTests a J ho w

end
end Tuza.ColorPlan.RegularIndex

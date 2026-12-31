import Tuza.UnsharedRefundTeam

/-! # Ordinary scarce purchases suffice in the presence of the released bases -/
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

theorem refund_scarce (hY : Y.normalized) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    ∃ A : Order V → C.MarkBuy,
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) +
        X.totalOrders P (Y.orders X Y.freeTests h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ Y.freeTests) T) ≤
          86 * C.scarceSites.card + 86 * D.card ∧
      ∀ Z : C.MarkBuy, SupportsReleases K Z →
      (∀ π, Honors K (supplemented (C := C) (A π) Z) (X.claimList U' R')) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c ∪ Z true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.reservePriority D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X Y.freeTests h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ Y.freeTests) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c ∪ Z false σ c)) := by
  obtain ⟨B,hB⟩ := Y.external_tail h hi L M ∅ X P Y.freeTests K hd hY Y.free_subset
  refine ⟨B.batch.own,?_,?_⟩
  · have hf : (𝔼 π, markBill (C := C) (B.batch.own π)) ≤ ∑ i, B.price i := by
      rw [B.batch.own_mean]
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (27:ℚ)/4 * B.batch.lights.card)).trans B.batch.budget
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    have hs : (𝔼 π, (markBill (C := C) (B.batch.own π) : ℝ)) ≤ ∑ i, (B.price i : ℝ) := by
      simpa [Fintype.expect_eq_sum_div_card] using (Rat.cast_le (K := ℝ)).mpr hf
    have hp := B.paid
    rw [he,Y.free_zero] at hp
    linarith only [hp,hs]
  intro Z hZ
  refine ⟨?_,?_,?_⟩
  · intro π b σ c T hh hn hd
    rcases hh with ⟨rfl,a,e,k,I,hb⟩|⟨i,_,j,rfl,_⟩
    · exact hB a c σ T e k I hb hn (hd.mono_right (Subset.trans
        (subset_biUnion_of_mem (fun j => (B.rule j).tails c σ) (mem_univ a)) subset_union_left))
    let N := (R' i).request j
    have ht : N.base ∈ releasedEdges C := mem_biUnion.mpr ⟨N.book.val,N.book.property,N.fixed⟩
    exact hZ b σ c _ ⟨_,ht,N.mem_base⟩ hn (hd.mono_right subset_union_right)
  · intro π σ c a W e k I hnd hn ha
    have hpay : ∀ j : C.scarceSites, ∀ T f r, C.Incidence j.val T f r →
        (f = Y.first j → C.BasicKey f r → Y.obligation L M ∅ X P Y.freeTests j π T r) →
        ¬ K.secured true σ c T → ¬Disjoint T (B.batch.own π true σ c ∪ Z true σ c) := by
      intro j T f r J hm hs ht
      rcases (B.rule j).payHead π c σ T f r J hm hs with he|hl
      · exact disjoint_left.mp ht J.demand_mem (mem_union_left _
          (mem_biUnion.mpr ⟨j,mem_univ _,he⟩))
      obtain ⟨g,_,hb,_⟩ := (B.rule j).light T hl
      exact hZ true σ c _ (released_hit (mem_exteriorBases.mp hb).1) hs (ht.mono_right subset_union_right)
    obtain ⟨rfl,hk,U,p,hu,J,rfl,hU,ho⟩ :=
      Y.head_boundary h hi L M ∅ X P Y.freeTests (π := π)
        hpay a I hn ha
    refine ⟨U,p,hu,J,rfl,X.reserve_order h hi P L M Y a J hnd hk ho,hU,?_,
      fun ρ => Y.no_referral h hi L M ∅ X P Y.freeTests a ρ J ho⟩
    rintro z rfl w
    exact Y.order_regular h hi L M ∅ X P Y.freeTests a J ho w
  intro π σ c a W e k I hnd hn ha
  exact B.batch.tail_hit c σ a I hnd hn (ha.mono_right subset_union_left)

end
end Tuza.ColorPlan.RegularIndex

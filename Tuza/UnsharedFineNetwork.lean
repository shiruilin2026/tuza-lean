import Tuza.UnsharedFineShared

/-! # The reserve priority network with reduced fees for one-sided tickets -/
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

private theorem empty_eligible {ι α : Type*} [DecidableEq α] {D : Finset ι} {r a : ι → α}
    (M : ShortGrouping D r a) (Z : Finset ι) {i : ι} (hi : i ∈ M.eligible Z) :
    i ∈ M.eligible ∅ := by
  obtain ⟨hs,_,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs,notMem_empty _,hc⟩

include h hi

theorem fine_scarce (hY : Y.normalized) (H : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    ∃ A : Order V → C.MarkBuy,
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) +
        X.totalOrders P (Y.orders X Y.freeTests h.feasible) +
        (∑ T ∈ D, L.budget (Y.enlarged L M ∅ Y.freeTests) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card +
            (∑ i ∈ U', ((R' i).fineFee : ℝ)) ∧
      (∀ π, Honors K (A π) (X.claimList U' R')) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.reservePriority D π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X Y.freeTests h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ Y.freeTests) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨B,hB⟩ := Y.external_tail h hi L M ∅ X P Y.freeTests K hd hY Y.free_subset
  obtain ⟨A,H',hr,hl⟩ := X.stub_sheet h B.batch U' R' H ho
  refine ⟨B.batch.fineShared h A,?_,?_,?_,?_⟩
  · have hb := B.fine_billed A hl H'
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    have hs : (∑ j : X.Stubs U' R', (A.row (.inl j)).role.rate) = ∑ i ∈ U', (R' i).fee := by
      simp_rw [hr]
      exact X.stub_fee U' R'
    have hs' : (∑ j : X.Stubs U' R', if (A.row (.inl j)).role = .light then (1:ℚ) else 0) =
        ∑ i ∈ U', (R' i).lightCount := by
      simp_rw [hr]
      rw [← sum_coe_sort U' (fun i => (R' i).lightCount)]
      exact Fintype.sum_sigma _
    have hs'' : (∑ j : X.Stubs U' R', if (A.row (.inl j)).role = .heads then (1:ℚ) else 0) =
        ∑ i ∈ U', (R' i).headCount := by
      simp_rw [hr]
      rw [← sum_coe_sort U' (fun i => (R' i).headCount)]
      exact Fintype.sum_sigma _
    rw [he,hs,hs',hs'',Y.free_zero] at hb
    have ha : (𝔼 π, (markBill (C := C) (B.batch.fineShared h A π) : ℝ)) =
        ((𝔼 π, markBill (C := C) (B.batch.fineShared h A π) : ℚ) : ℝ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [ha]
    unfold TicketSite.fineFee TicketSite.netFee
    push_cast at hb ⊢
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    linarith only [hb]
  · intro π b σ c T hh hn hd
    rcases hh with ⟨rfl,a,e,k,I,hb⟩|⟨i,hi,j,rfl,hj⟩
    · exact hB a c σ T e k I hb hn (hd.mono_right (Subset.trans
        (subset_biUnion_of_mem (fun j => (B.rule j).tails c σ) (mem_univ a)) subset_union_right))
    let u : X.Stubs U' R' := ⟨⟨i,hi⟩,j⟩
    have he : A.row (.inl u) = (R' i).request j := hr u
    rw [← he] at hd hj
    exact A.fine_hit A.plain h.feasible H' (.inl u) σ hj
      (hd.mono_right subset_union_left)
  · intro π σ c a W e k I hnd hn ha
    obtain ⟨rfl,hk,U,p,hu,J,rfl,hU,ho⟩ :=
      Y.head_boundary h hi L M ∅ X P Y.freeTests (π := π)
        (fun j _ _ _ H hn hm => B.batch.fine_head h A hl π σ c j H hn hm) a I hn ha
    refine ⟨U,p,hu,J,rfl,X.reserve_order h hi P L M Y a J hnd hk ho,hU,?_,
      fun ρ => Y.no_referral h hi L M ∅ X P Y.freeTests a ρ J ho⟩
    rintro z rfl w
    exact Y.order_regular h hi L M ∅ X P Y.freeTests a J ho w
  intro π σ c a W e k I hnd hn ha
  exact B.batch.tail_hit c σ a I hnd hn (ha.mono_right subset_union_right)

theorem fine_pair (H : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.CarePages P K (C.scarceSites ∪ D) (X.reservePair L M) (X.claimList U' R')
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + ∑ i ∈ U', ((R' i).fineFee : ℝ)) := by
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨A,hp,hA,hh,ht⟩ := X.fine_scarce h hi P K L M Y U' R' hY H ho hd
  obtain ⟨B,U,hcost,hB⟩ := L.pool_settles h hi M (Y.enlarged L M ∅ Y.freeTests) K X P
  let Q := Y.orders X Y.freeTests h.feasible
  let a (π : Order V) := (markBill (C := C) (A π) : ℝ) + X.totalOrders P Q
  let b (ρ : PageDraw V) := (markBill (C := C) (B ρ) : ℝ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2,?_,?_⟩
  · rw [expect_add_distrib,mean_first a,mean_second b]
    unfold a
    rw [expect_add_distrib,Fintype.expect_const]
    exact (add_le_add le_rfl hcost).trans hp
  rintro ⟨π,ρ⟩
  let R (b : Bool) := if b then Q else U ρ
  refine ⟨fun coin σ c => A π coin σ c ∪ B ρ coin σ c,X.combineOrders R,?_,
    fun b σ c T hZ hu ha => hA π b σ c T hZ hu (ha.mono_right subset_union_left),?_⟩
  · have hm := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) (A π) (B ρ))
    rw [Rat.cast_add] at hm
    change _ ≤ a π + b ρ
    unfold a b R
    linarith only [hm,X.paired_price P Q (U ρ)]
  intro coin σ c S hs T e k I hd' hn hdis
  have ha := hdis.mono_right subset_union_left
  have hb := hdis.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · let i : C.scarceSites := ⟨S,hs⟩
    cases coin
    · exact False.elim (ht π σ c i T e k I hd' hn ha)
    obtain ⟨V',f,hu,J,rfl,hRule,hnd,hq,href⟩ := hh π σ c i T e k I hd' hn ha
    refine ⟨rfl,V',f,k,J,rfl,.inl hRule,?_,hnd,fun z he w =>
      X.combineOrders_sub R true w z f true (hq z he w)⟩
    intro hu'
    exact href ρ (hB ρ true σ c V' ((mem_union.mp hu').resolve_left hu) _ _ _
      (partner J h.feasible) hn hb).1
  obtain ⟨hr,hq⟩ := hB ρ coin σ c S hs T e k I hn hb
  obtain ⟨hel,he,hcoin,⟨m,j,E,hj⟩,hnot,V',f,r,J,hT⟩ := id hr
  subst T coin e
  have hx : shortLaw C S (L.long S) f r := ⟨_,_,_,_,_,E,hnot⟩
  have hnd := short_required h hi J hx
  refine ⟨rfl,V',f,r,J,rfl,.inr ⟨⟨hs,hx,j,E.book,E.spoke,hj⟩,empty_eligible M _ hel,rfl,hnot⟩,?_,hnd,?_⟩
  · intro hu
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨W,p,_,J',heq,_,_,_,href⟩ :=
        hh π σ c ⟨V',hu⟩ _ _ _ (partner J h.feasible) hnd hn ha
      obtain ⟨h₁,h₂⟩ := reverse_edges J J' heq h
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

theorem fine_main [Nonempty V] (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke) :
    X.CarePages P K X.mainGroup (X.reserveGroup L N) (X.claimList U' R')
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card + ∑ i ∈ U', ((R' i).fineFee : ℝ))) := by
  obtain ⟨long,H⟩ := X.choose_Y
  have A := X.head_team P K (X.fan_group h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  obtain ⟨q,hq,hA⟩ := X.fine_pair h hi P K L N U' R' HF ho X.short_external
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add le_rfl hq
  intro w
  refine X.join_care h P K A (hA w) ?_
  rintro S T e f r J B (⟨⟨⟨⟨_,hp,_⟩,_⟩,_⟩,_⟩|⟨⟨_,hk,_⟩,_⟩)
  · exact main_cross J B (.inl hp) h hi
  exact main_cross J B (.inr hk) h hi

theorem fine_net_all [Nonempty V] (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke)
    (HF : X.Flat (X.outsiders X.paidSitesAll) R') :
    X.CarePages P K X.paidSitesAll (X.reserveSelected L N)
      (X.claimList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice + ∑ i ∈ X.outsiders X.paidSitesAll, ((R' i).fineFee : ℝ)) := by
  obtain ⟨q,hq,hA⟩ := X.fine_main h hi P K (X.outsiders X.paidSitesAll) R' HF X.outside_scarce L N
  refine ⟨fun w => 86 * X.independentSites.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.CareTeam K P X.mainGroup (X.reserveSelected L N w)
      (X.claimList (X.outsiders X.paidSitesAll) R') (q w) := by
    obtain ⟨A,Q,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care h P K (X.independent_team h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  exact H'

end
end Tuza.ColorPlan.RegularIndex

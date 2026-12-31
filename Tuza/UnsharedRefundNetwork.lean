import Tuza.UnsharedRefundScarce

/-! # Pricing the reserve network without ticket charges -/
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

set_option maxHeartbeats 400000 in
theorem refund_pair
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.RefundPages P K (C.scarceSites ∪ D) (X.reservePair L M) (X.claimList U' R')
      (86 * C.scarceSites.card + 86 * D.card) := by
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨A,hp,hAZ⟩ := X.refund_scarce h hi P K L M Y U' R' hY hd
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
  refine ⟨fun coin σ c => A π coin σ c ∪ B ρ coin σ c,X.combineOrders R,?_,?_⟩
  · have hm := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) (A π) (B ρ))
    rw [Rat.cast_add] at hm
    change _ ≤ a π + b ρ
    unfold a b R
    linarith only [hm,X.paired_price P Q (U ρ)]
  intro Z hZ
  obtain ⟨hA,hh,ht⟩ := hAZ Z hZ
  refine ⟨fun b σ c T hT hu ha => hA π b σ c T hT hu
    (ha.mono_right (union_subset_union subset_union_left (Subset.refl _))),?_⟩
  intro coin σ c S hs T e k I hd' hn hdis
  have ha := hdis.mono_right (union_subset_union subset_union_left (Subset.refl _))
  have hb := (hdis.mono_right subset_union_left).mono_right subset_union_right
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

theorem refund_main [Nonempty V] (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke) :
    X.RefundPages P K X.mainGroup (X.reserveGroup L N) (X.claimList U' R')
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 86 * X.shortMembers.card)) := by
  obtain ⟨long,H⟩ := X.choose_Y
  have A := X.head_team P K (X.fan_group h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  obtain ⟨q,hq,hA⟩ := X.refund_pair h hi P K L N U' R' X.short_external
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add le_rfl hq
  intro w
  refine X.join_refund h P K A (hA w) ?_
  rintro S T e f r J B (⟨⟨⟨⟨_,hp,_⟩,_⟩,_⟩,_⟩|⟨⟨_,hk,_⟩,_⟩)
  · exact main_cross J B (.inl hp) h hi
  exact main_cross J B (.inr hk) h hi

theorem refund_net_cheap [Nonempty V] (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke) :
    X.RefundPages P K X.paidSitesAll (X.reserveSelected L N)
      (X.claimList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice - 14 * C.release.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) := by
  obtain ⟨q,hq,hA⟩ := X.refund_main h hi P K (X.outsiders X.paidSitesAll) R' L N
  refine ⟨fun w => 86 * X.independentSites.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.RefundTeam K P X.mainGroup (X.reserveSelected L N w)
      (X.claimList (X.outsiders X.paidSitesAll) R') (q w) := by
    obtain ⟨A,Q,hp,hAR⟩ := hA w
    refine ⟨A,Q,hp,?_⟩
    intro Z hZ
    obtain ⟨hc,hR⟩ := hAR Z hZ
    refine ⟨hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_refund h P K (X.independent_team_givers h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  exact H'

end
end Tuza.ColorPlan.RegularIndex

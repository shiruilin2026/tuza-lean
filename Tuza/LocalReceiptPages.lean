import Tuza.LocalReceipts

/-! # Serving both types of claim throughout the entire priority construction -/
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


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

variable {J : Type*} [Fintype J] (R19 : J → C.Short19Request)
include h hi

theorem receipt_pair (H : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.LocalCarePages P K (C.scarceSites ∪ D) (X.combinedRule L) (withReceipts R19 (X.claimList U' R'))
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + 12 * Fintype.card J + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * D.card) := by
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A, hl, hp, hA, hh, ht⟩ := X.care_receipts h hi P K L M Y U' R' R19 hY H ho hd
  obtain ⟨B, U, u, hu, hcost, hB⟩ :=
    L.pool_settles_local h hi M (Y.enlarged L M ∅ (Y.inbox19 R19)) K X P
  let Q := Y.orders X (Y.inbox19 R19) h.feasible
  let a (π : Order V) := (markBill (C := C) (A π) : ℝ) + X.totalOrders P Q
  let b (ρ : PageDraw V) := C.tallyWeight (u ρ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2, ?_, ?_⟩
  · rw [expect_add_distrib, mean_first a, mean_second b]
    unfold a
    rw [expect_add_distrib, Fintype.expect_const]
    exact (add_le_add le_rfl hcost).trans (hp.trans (add_le_add
      (add_le_add le_rfl (by
        simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => (Y.debit_bounds R19 j).2)))
      le_rfl))
  rintro ⟨π, ρ⟩
  let R (b : Bool) := if b then Q else U ρ
  refine ⟨_, X.combineOrders R, _, (hl π).union (hu ρ), ?_,
    fun b σ c T hZ hu ha => hA π b σ c T hZ hu (ha.mono_right subset_union_left), ?_⟩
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

theorem receipt_main [Nonempty V] (HF : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (L : C.KLabels X.shortMembers) :
    X.LocalCarePages P K X.mainGroup (X.allRule L) (withReceipts R19 (X.claimList U' R'))
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card + 12 * Fintype.card J + ∑ i ∈ U', ((R' i).fee : ℝ)))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
  obtain ⟨long, H⟩ := X.choose_Y
  have A := X.head_team_local P K (X.fan_group_local h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  obtain ⟨q, hq, hA⟩ := X.receipt_pair h hi P K L U' R' R19 HF ho X.short_external
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w, ?_, ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add le_rfl hq
  intro w
  refine X.join_care_local h P K A (hA w) ?_
  rintro S T e f r J B (⟨_, hp, _⟩|⟨_, hk, _⟩)
  · exact main_cross J B (.inl hp) h hi
  exact main_cross J B (.inr hk) h hi


theorem receipt_all [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) :
    X.LocalCarePages P K X.paidSitesAll (X.selectedRule L)
      (withReceipts R19 (X.claimList U' R'))
      (X.mainPrice + 12 * Fintype.card J + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * X.paidSitesAll.card) := by
  obtain ⟨q,hq,hA⟩ := X.receipt_main h hi P K U' R' R19 HF ho L
  refine ⟨fun w => 86 * X.independentSites.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.LocalCare K P X.mainGroup (X.selectedRule L w)
      (withReceipts R19 (X.claimList U' R')) (q w)
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
    obtain ⟨A,Q,u,hl,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,u,hl,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care_local h P K (X.independent_team_local h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  obtain ⟨A,Q,u,hl,hp,hc,hr⟩ := H'
  refine ⟨A,Q,u,hl.relax (by decide) ?_,hp,hc,hr⟩
  rw [X.all_card,Nat.cast_add]
  linarith only [X.main_team_terms,Nat.cast_nonneg (α := ℝ) X.independentSites.card]

end
end Tuza.ColorPlan.RegularIndex


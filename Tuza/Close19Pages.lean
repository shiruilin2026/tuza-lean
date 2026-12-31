import Tuza.Close19Register

/-! # Merged pages with the actual priority payments -/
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

variable {J : Type*} [Fintype J] (R19 : J → C.KRequest19 D)

variable (hY : Y.normalized)
include h hi hY

theorem priced19_pair (H : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.LocalCarePages P K (C.scarceSites ∪ D) (X.combinedRule L) (withKClaims R19 (X.claimList U' R'))
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + (12 * Fintype.card J - KRequest19.fullRefund Y R19) + ∑ i ∈ U', ((R' i).after19 : ℝ))
      19 (packingNumber G + 2 * D.card) := by
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A, hl, hp, hA, hh, ht⟩ := X.care_net19 h hi P K L M Y U' R'
    (KRequest19.batch R19) (KRequest19.pre R19) hY H ho hd
  obtain ⟨B, U, u, hu, hcost, hB⟩ :=
    L.pool_settles_local h hi M (Y.enlarged L M (KRequest19.pre R19) (Y.inbox19 (KRequest19.batch R19))) K X P
  let Q := Y.orders X (Y.inbox19 (KRequest19.batch R19)) h.feasible
  let a (π : Order V) := (markBill (C := C) (A π) : ℝ) + X.totalOrders P Q
  let b (ρ : PageDraw V) := C.tallyWeight (u ρ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2, ?_, ?_⟩
  · rw [expect_add_distrib, mean_first a, mean_second b]
    unfold a
    rw [expect_add_distrib, Fintype.expect_const]
    refine (add_le_add le_rfl hcost).trans (hp.trans ?_)
    linarith only [KRequest19.total_actual Y R19 L]
  rintro ⟨π, ρ⟩
  let R (b : Bool) := if b then Q else U ρ
  refine ⟨_, X.combineOrders R, _, (hl π).union (hu ρ), ?_, ?_, ?_⟩
  · rw [C.tally_add, C.tally_exact]
    change _ ≤ a π + b ρ
    unfold a b R
    linarith only [X.paired_price P Q (U ρ)]
  · intro coin σ c T hT hn ha
    rcases hT with hT|⟨j,rfl⟩
    · exact hA π coin σ c T (.inl hT) hn (ha.mono_right subset_union_left)
    by_cases hs : (R19 j).dest.val ∈ C.scarceSites
    · let i : KRequest19.scarce R19 := ⟨j,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
      exact hA π coin σ c _ (.inr ⟨i,rfl⟩) hn (ha.mono_right subset_union_left)
    obtain ⟨hd,hp⟩ := KRequest19.due R19 j hs
    have H := (hB ρ coin σ c _ hd _ _ _ (partner (R19 j).joined h.feasible) hn
      (ha.mono_right subset_union_right)).1
    have H' := H.1
    simp only [ShortGrouping.eligible,mem_filter] at H'
    exact H'.2.1 (mem_union_left _ hp)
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

end
end Tuza.ColorPlan.RegularIndex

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

variable {I J : Type*} [Fintype I] [Fintype J]
    (Yreq : I → C.KRequest19 X.fanMembers) (Kreq : J → C.KRequest19 X.shortMembers)
    (hy : ∀ i, (Yreq i).dest.val ∈ X.fanMembers)

variable (hY : Y.normalized)
include h hi hy hY

theorem priced19_main [Nonempty V] (HF : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) (L : C.KLabels X.shortMembers) :
    X.LocalCarePages P K X.mainGroup (X.allRule L)
      (X.withAll19 Yreq Kreq (X.claimList U' R'))
      (169/2 * X.fanMembers.card + 9 * Fintype.card I +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card +
          (12 * Fintype.card J - KRequest19.fullRefund Y Kreq) + ∑ i ∈ U', ((R' i).after19 : ℝ)))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
  obtain ⟨y,hy,hfan⟩ := X.fan_receipts19 h hi P K Yreq hy
  obtain ⟨k,hk,hbook⟩ := X.priced19_pair h hi P K L Y U' R' Kreq hY HF ho X.short_external
  refine ⟨fun w => y w + k w,?_,fun w => ?_⟩
  · rw [expect_add_distrib]
    exact add_le_add hy hk
  have cross : ∀ S U e f r, C.PriorityJoin S U e f r →
      fanLaw C S e f r → X.combinedRule L w U f e r → False := by
    rintro S T e f r J B (⟨_,hp,_⟩|⟨_,hk,_⟩)
    · exact main_cross J B (.inl hp) h hi
    exact main_cross J B (.inr hk) h hi
  obtain ⟨A,Q,α,ha,hA,hY,hD⟩ := hfan w
  obtain ⟨B,R,β,hb,hB,hK,hE⟩ := hbook w
  let W := fun j : Bool => if j then Q else R
  refine ⟨_, X.combineOrders W, _, ha.union hb, ?_, ?_, ?_⟩
  · rw [C.tally_add]
    unfold W
    linarith only [hA, hB, X.paired_price P Q R]
  · intro b σ c T hT hn hd
    rcases hT with hT|⟨i,rfl⟩|hT
    · exact hK b σ c T (.inl hT) hn (hd.mono_right subset_union_right)
    · exact hY b σ c i hn (hd.mono_right subset_union_left)
    exact hK b σ c T (.inr hT) hn (hd.mono_right subset_union_right)
  intro b σ c S hs T e k I hdisp hn hd
  have ha := hd.mono_right subset_union_left
  have hb := hd.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨rfl, U, f, r, J, rfl, hL, hu, hn', hq⟩ := hD b σ c S hs T e k I hdisp hn ha
    refine ⟨rfl, U, f, r, J, rfl, .inl hL, ?_, hn',
      fun z hz w => X.combineOrders_sub W true w z f true (hq z hz w)⟩
    intro hU
    obtain ⟨_, V', g, t, J', he, hM, _⟩ := hE true σ c U ((mem_union.mp hU).resolve_left hu) _
      f r (partner J h.feasible) hn' hn hb
    obtain ⟨rfl, rfl⟩ := reverse_edges J J' he h
    exact cross _ _ _ _ _ J hL hM
  obtain ⟨rfl, U, f, r, J, rfl, hM, hu, hn', hq⟩ := hE b σ c S hs T e k I hdisp hn hb
  refine ⟨rfl, U, f, r, J, rfl, .inr hM, ?_, hn',
    fun z hz w => X.combineOrders_sub W false w z f true (hq z hz w)⟩
  intro hU
  obtain ⟨_, V', g, t, J', he, hL, _⟩ := hD true σ c U ((mem_union.mp hU).resolve_right hu) _
    f r (partner J h.feasible) hn' hn ha
  obtain ⟨rfl, rfl⟩ := reverse_edges J J' he h
  exact cross _ _ _ _ _ J.flip hL hM

theorem priced19_all [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) :
    X.LocalCarePages P K X.paidSitesAll (X.selectedRule L)
      (X.withAll19 Yreq Kreq (X.claimList U' R'))
      (X.mainPrice + (9 * Fintype.card I + 12 * Fintype.card J - KRequest19.fullRefund Y Kreq) + ∑ i ∈ U', ((R' i).after19 : ℝ))
      19 (packingNumber G + 2 * X.paidSitesAll.card) := by
  obtain ⟨q,hq,hA⟩ := X.priced19_main h hi P K Y U' R' Yreq Kreq hy hY HF ho L
  refine ⟨fun w => 86 * X.independentSites.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.LocalCare K P X.mainGroup (X.selectedRule L w)
      (X.withAll19 Yreq Kreq (X.claimList U' R')) (q w)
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

variable {Z' : Finset (Edges V)} {m a : ℝ}


theorem priced19_clients [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (he : Disjoint X.paidSitesAll Z')
    {B : C.MarkBuy} {u : C.MarkTally} (hu : C.MarkBound B u 19 m)
    (hm : m ≤ 2 * Z'.card) (hb : C.tallyWeight u ≤ a)
    (hs : ∀ b σ c, ∀ S ∈ Z', ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T → Disjoint T (B b σ c) → X.withAll19 Yreq Kreq (X.claimList U' R') b c T) :
    X.LocalCarePages P K (X.paidSitesAll ∪ Z') (X.selectedRule L)
      (X.claimList U' R')
      (X.mainPrice + (a + (9 * Fintype.card I + 12 * Fintype.card J - KRequest19.fullRefund Y Kreq)) + ∑ i ∈ U', ((R' i).after19 : ℝ))
      19 (packingNumber G + 2 * (X.paidSitesAll ∪ Z').card) := by
  obtain ⟨cost,hcost,ha⟩ := X.priced19_all h hi P K Y U' R' Yreq Kreq hy hY L HF ho
  refine ⟨fun w => cost w + a, ?_, fun w => ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    linarith only [hcost]
  obtain ⟨D,Q,v,hv,hd,hr,ht⟩ := ha w
  refine ⟨_,Q,_,(hv.union hu).relax le_rfl ?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint he,Nat.cast_add]
    linarith only [hm]
  · rw [C.tally_add]
    linarith only [hd,hb]
  · intro b σ c T hz hn hx
    exact hr b σ c T (.inl hz) hn (hx.mono_right subset_union_left)
  intro b σ c S hS T e k I hnd hn hx
  have hd' := hx.mono_right subset_union_left
  have hb' := hx.mono_right subset_union_right
  have hmiss (U) (hU : U ∈ Z') (g t) (J : C.Incidence U T g t)
      (hne : ¬ C.Dispensable U T) : False := by
    exact hr b σ c T (hs b σ c U hU T g t J hne hn hb') hn hd'
  rcases mem_union.mp hS with hS|hS
  · obtain ⟨hc,U,g,t,J,he,hw,hout,hu',ho⟩ := ht b σ c S hS T e k I hnd hn hd'
    refine ⟨hc,U,g,t,J,he,hw,fun hU => ?_,hu',ho⟩
    exact hmiss U ((mem_union.mp hU).resolve_left hout) g t (he.symm ▸ partner J h.feasible) hu'
  exact False.elim (hmiss S hS e k I hnd)

end
end Tuza.ColorPlan.RegularIndex




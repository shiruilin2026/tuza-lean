import Tuza.Short19KRequest

/-! # Simultaneous prepaid K sites and scarce requests -/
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


variable {J : Type*} [Fintype J] (R19 : J → C.KRequest19 D)

/-- In addition to the ordinary residual rule, the same purchase gives
the sending groups a certificate for every requested contact. -/
def PaidK19 (E : Finset (Edges V)) (W : JointDraw V → GroupLaw V) (q n : ℝ) : Prop :=
  ∃ cost : JointDraw V → ℝ, (𝔼 w, cost w) ≤ q ∧ ∀ w,
    ∃ (B : C.MarkBuy) (Q : X.Orders) (u : C.MarkTally), C.MarkBound B u 19 n ∧
      C.tallyWeight u + X.totalOrders P Q ≤ cost w ∧
      (∀ b σ c j, ¬ K.secured b σ c (R19 j).contact →
        ¬ Disjoint (R19 j).contact (B b σ c)) ∧ X.TeamRoute K E (W w) B Q

include h hi in
theorem teamK19 (hY : Y.normalized) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.PaidK19 P K R19 (C.scarceSites ∪ D) (X.combinedRule L)
      (86 * C.scarceSites.card + 14 * C.release.card + (∑ T ∈ D, L.budget (KRequest19.pre R19) T) + ∑ j, Y.debit19 (KRequest19.batch R19) j)
      (packingNumber G + 2 * D.card) := by
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A, hl, hp, hrec, hh, ht⟩ := X.install_pre19 h hi P K L M Y
    (KRequest19.batch R19) (KRequest19.pre R19) hd hY
  obtain ⟨B, U, u, hu, hcost, hB⟩ :=
    L.pool_settles_local h hi M (Y.enlarged L M (KRequest19.pre R19) (Y.inbox19 (KRequest19.batch R19))) K X P
  let Q := Y.orders X (Y.inbox19 (KRequest19.batch R19)) h.feasible
  let a (π : Order V) := (markBill (C := C) (A π) : ℝ) + X.totalOrders P Q
  let b (ρ : PageDraw V) := C.tallyWeight (u ρ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2, ?_, ?_⟩
  · rw [expect_add_distrib, mean_first a, mean_second b]
    unfold a
    rw [expect_add_distrib, Fintype.expect_const]
    exact (add_le_add le_rfl hcost).trans hp
  rintro ⟨π, ρ⟩
  let R (b : Bool) := if b then Q else U ρ
  refine ⟨_, X.combineOrders R, _, (hl π).union (hu ρ), ?_, ?_, ?_⟩
  · rw [C.tally_add, C.tally_exact]
    change _ ≤ a π + b ρ
    unfold a b R
    linarith only [X.paired_price P Q (U ρ)]
  · intro coin σ c j hn ha
    by_cases hs : (R19 j).dest.val ∈ C.scarceSites
    · let i : KRequest19.scarce R19 := ⟨j,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
      exact hrec π coin σ c i hn (ha.mono_right subset_union_left)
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
    · exact False.elim (ht π σ c i T e k I (.inl hd') hn ha)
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

variable {X P K R19} {E Z : Finset (Edges V)} {W : JointDraw V → GroupLaw V}
    {q n a m : ℝ}

omit [Fintype J] in
include h in
theorem PaidK19.absorb (A : X.PaidK19 P K R19 E W q n) {B : C.MarkBuy}
    {u : C.MarkTally} (hu : C.MarkBound B u 19 m) (hb : C.tallyWeight u ≤ a)
    (hs : ∀ b σ c, ∀ S ∈ Z, ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T → Disjoint T (B b σ c) → ∃ j, (R19 j).contact = T) :
    X.LocalPageTeam P K (E ∪ Z) (fun w S e f r => S ∈ E ∧ W w S e f r) (q+a) 19 (n+m) := by
  obtain ⟨cost,hcost,ha⟩ := A
  refine ⟨fun w => cost w + a, ?_, fun w => ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add hcost le_rfl
  obtain ⟨D,Q,v,hv,hd,hr,ht⟩ := ha w
  refine ⟨_,Q,_,hv.union hu,?_,?_⟩
  · rw [C.tally_add]
    linarith only [hd,hb]
  intro b σ c S hS T e k I hnd hn hx
  have hd' := hx.mono_right subset_union_left
  have hb' := hx.mono_right subset_union_right
  have hmiss (U) (hU : U ∈ Z) (g t) (J : C.Incidence U T g t)
      (hne : ¬ C.Dispensable U T) : False := by
    obtain ⟨j,he⟩ := hs b σ c U hU T g t J hne hn hb'
    have H := hr b σ c j
    rw [he] at H
    exact H hn hd'
  rcases mem_union.mp hS with hS|hS
  · obtain ⟨hc,U,g,t,J,he,hw,hout,hu',ho⟩ := ht b σ c S hS T e k I hnd hn hd'
    refine ⟨hc,U,g,t,J,he,⟨hS,hw⟩,fun hU => ?_,hu',ho⟩
    exact hmiss U ((mem_union.mp hU).resolve_left hout) g t (he.symm ▸ partner J h.feasible) hu'
  exact False.elim (hmiss S hS e k I hnd)

variable (X P K)
include h hi in
theorem settleK19 [Nonempty V] (R19 : J → C.KRequest19 X.shortMembers)
    (L : C.KLabels X.shortMembers) {B : C.MarkBuy}
    {u : C.MarkTally} (hu : C.MarkBound B u 19 m) (hb : C.tallyWeight u ≤ a)
    (hs : ∀ b σ c, ∀ S ∈ Z, ∀ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      ¬ K.secured b σ c T → Disjoint T (B b σ c) → ∃ j, (R19 j).contact = T) :
    X.LocalPageTeam P K (X.mainGroup ∪ Z) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (a + 12 * Fintype.card J - KRequest19.refund R19))
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card) + m) := by
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨q,hq,hA⟩ :=
    (X.teamK19 h hi P K L Y R19 hY X.short_external).absorb h hu hb hs
  have hp := KRequest19.total R19 L Y
  obtain ⟨long, H⟩ := X.choose_Y
  have A := X.head_team_local P K (X.fan_group_local h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  rw [mainGroup,union_assoc,add_assoc _ _ m]
  refine ⟨fun w => 169/2 * X.fanMembers.card + q w, ?_, ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    linarith only [hp,hq]
  intro w
  have AA : X.LocalTeam K P X.fanMembers (fun S e f r => S ∈ X.fanMembers ∧ fanLaw C S e f r)
      (169/2 * X.fanMembers.card) 12 X.fanMembers.card := by
    obtain ⟨D,Q,u,hl,hp,ht⟩ := A
    refine ⟨D,Q,u,hl,hp,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := ht b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H := X.union_team_local h P K AA (hA w) (by
    rintro S T e f r J ⟨_,B⟩ ⟨_,(⟨_,hp,_⟩|⟨_,hk,_⟩)⟩
    · exact main_cross J B (.inl hp) h hi
    exact main_cross J B (.inr hk) h hi)
  obtain ⟨D,Q,u,hl,hp,ht⟩ := H
  refine ⟨D,Q,u,hl,hp,?_⟩
  intro b σ c S hs T e k I hd hn ha
  obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := ht b σ c S hs T e k I hd hn ha
  refine ⟨hb,U,f,r,J,he,?_,hu,hnd,hq⟩
  rcases hL with ⟨hS,hf⟩|⟨hS,hf⟩
  · exact ⟨mem_union_left _ hS,.inl hf⟩
  exact ⟨mem_union_right _ hS,.inr hf⟩

end
end Tuza.ColorPlan.RegularIndex

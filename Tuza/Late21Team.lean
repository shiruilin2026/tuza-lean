import Tuza.Late21Service

/-! # Mixed G/Z sites, scarce sites, and page draws -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable {J : Type*} [Fintype J] (R19 : J → C.Short19Request)

variable {Z U : Finset (Edges V)} {q n : ℝ}
    (W : LatePair.RequestAccount C Z U q n)
    (ho : Disjoint Z C.scarceSites)
    (hs : ∀ T ∈ U, ∃ j, (R19 j).contact = T)
include h hi W ho hs

theorem paid21 (hY : Y.normalized) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.Paid19 P K R19 ((C.scarceSites ∪ D) ∪ Z)
      (fun w S e f r => S ∈ C.scarceSites ∪ D ∧ X.combinedRule L w S e f r)
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + (∑ j, Y.debit19 R19 j) + q)
      (packingNumber G + n + 2 * D.card) := by
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A,v,hl,hp,hz,hr,hh,ht⟩ := X.install21 h hi P K L M Y R19 W ho hs hd hY
  obtain ⟨B, U, u, hu, hcost, hB⟩ :=
    L.pool_settles_local h hi M (Y.enlarged L M ∅ (Y.inbox19 R19)) K X P
  let Q := Y.orders X (Y.inbox19 R19) h.feasible
  let a (π : Order V) := C.tallyWeight (v π) + X.totalOrders P Q
  let b (ρ : PageDraw V) := C.tallyWeight (u ρ) + X.totalOrders P (U ρ)
  refine ⟨fun w => a w.1 + b w.2, ?_, ?_⟩
  · rw [expect_add_distrib, mean_first a, mean_second b]
    unfold a
    rw [expect_add_distrib, Fintype.expect_const]
    exact (add_le_add le_rfl hcost).trans hp
  rintro ⟨π, ρ⟩
  let R (b : Bool) := if b then Q else U ρ
  refine ⟨_, X.combineOrders R, _, (hl π).union (hu ρ), ?_,
    fun b σ c j hn hd => hr π b σ c j hn (hd.mono_right subset_union_left), ?_⟩
  · rw [C.tally_add]
    change _ ≤ a π + b ρ
    unfold a b R
    linarith only [X.paired_price P Q (U ρ)]
  intro coin σ c S hs T e k I hd' hn hdis
  have ha := hdis.mono_right subset_union_left
  have hb := hdis.mono_right subset_union_right
  have free (V' : Edges V) (f r) (J : C.PriorityJoin S V' e f r)
      (he : T = {e,f,r}) (hv : V' ∈ Z) : False := by
    subst T
    exact hz π coin σ c V' hv _ _ _ (partner J h.feasible) hn ha
  rcases mem_union.mp hs with hmem|hmem
  case inr => exact False.elim (hz π coin σ c S hmem T e k I hn ha)
  rcases mem_union.mp hmem with hs|hs
  · let i : C.scarceSites := ⟨S, hs⟩
    cases coin
    · exact False.elim (ht π σ c i T e k I (.inl hd') hn ha)
    obtain ⟨V', f, hu, J, rfl, hRule, hnd, hq, href⟩ := hh π σ c i T e k I hd' hn ha
    refine ⟨rfl, V', f, k, J, rfl, ⟨hmem,.inl hRule⟩, ?_, hnd, fun z he w =>
      X.combineOrders_sub R true w z f true (hq z he w)⟩
    intro hu'
    have hu' := (mem_union.mp hu').resolve_right (free _ _ _ J rfl)
    exact href ρ (hB ρ true σ c V' ((mem_union.mp hu').resolve_left hu) _ _ _
      (partner J h.feasible) hn hb).1
  obtain ⟨hr, hq⟩ := hB ρ coin σ c S hs T e k I hn hb
  obtain ⟨_, he, hcoin, ⟨m, j, E, hj⟩, hnot, V', f, r, J, hT⟩ := id hr
  subst T coin e
  have hx : shortLaw C S (L.long S) f r := ⟨_, _, _, _, _, E, hnot⟩
  have hnd := short_required h hi J hx
  refine ⟨rfl, V', f, r, J, rfl, ⟨hmem,.inr ⟨hs, hx, j, E.book, E.spoke, hj⟩⟩, ?_, hnd, ?_⟩
  · intro hu
    have hu := (mem_union.mp hu).resolve_right (free _ _ _ J rfl)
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

theorem team21 (hY : Y.normalized) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.LocalPageTeam P K ((C.scarceSites ∪ D) ∪ Z)
      (fun w S e f r => S ∈ C.scarceSites ∪ D ∧ X.combinedRule L w S e f r)
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + (∑ j, Y.debit19 R19 j) + q)
      19 (packingNumber G + n + 2 * D.card) := by
  obtain ⟨p,hp,hw⟩ := X.paid21 h hi P K L Y R19 W ho hs hY hd
  refine ⟨p,hp,fun w => ?_⟩
  obtain ⟨B,Q,u,hl,hq,_,ht⟩ := hw w
  exact ⟨B,Q,u,hl,hq,ht⟩

theorem settle21 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.mainGroup ∪ Z) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (q + 12 * Fintype.card J))
      19 (X.fanMembers.card + (packingNumber G + n + 2 * X.shortMembers.card)) := by
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨q,hq,hA⟩ :=
    X.team21 h hi P K L Y R19 W ho hs hY X.short_external
  have hp : (∑ j, Y.debit19 R19 j) ≤ 12 * Fintype.card J := by
    simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => (Y.debit_bounds R19 j).2)
  obtain ⟨long, H⟩ := X.choose_Y
  have A := X.head_team_local P K (X.fan_group_local h hi P K long
    (D := X.fanMembers) (fun S hs => H S (mem_sdiff.mp hs).1))
  rw [mainGroup,union_assoc]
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


import Tuza.Short19KRequest
import Tuza.Unified19Register

/-! # K prepayments and scarce receipts sharing the ordinary claim register -/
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

def withKClaims (H : Claim V) : Claim V :=
  fun b c T => H b c T ∨ ∃ j, (R19 j).contact = T

include h hi

theorem unified_pair (H : X.Flat U' R') (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.LocalCarePages P K (C.scarceSites ∪ D) (X.combinedRule L) (withKClaims R19 (X.claimList U' R'))
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card + (12 * Fintype.card J - KRequest19.refund R19) + ∑ i ∈ U', ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * D.card) := by
  obtain ⟨Y,hY⟩ := scarce_tail_table h hi
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A, hl, hp, hA, hh, ht⟩ := X.care_pre19 h hi P K L M Y U' R'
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
    linarith only [KRequest19.total R19 L Y]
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

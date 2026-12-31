import Tuza.NormalizedGap

/-! # The unrestricted bound suffices to extract the full gain from a local bill -/
namespace Tuza
open Finset Signs Spread
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {d : ℕ} {L : ℝ}
    {U : Cube (Fintype.card V) → PaidCover (triangles G)}


theorem IsOptimal.agreement_unconditional (h : IsOptimal (triangles G) F)
    {X : Finset V} {B : Finset (Sym2 V)} (hx : X.card < supportRadius G F)
    (hB : ∀ e ∈ occupied F, (∀ v ∈ e, v ∉ X) → e ∈ B) :
    27 * packingNumber G + 100 * coveringNumber G ≤ 100 * B.card := by
  have hs : occupied F \ incidentSupport F X ⊆ B := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    exact hB e he fun v hv hX => hn (mem_filter.mpr ⟨he, v, hX, hv⟩)
  have hc := card_le_card hs
  have hi := incidentSupport_small hx
  have hd := card_sdiff_add_card_eq_card
    (show incidentSupport F X ⊆ occupied F from filter_subset _ _)
  have ho := h.support_size
  have ht := bound3022915 G
  omega

namespace PaidHeads

variable (H : PaidHeads F d L U) (h : IsOptimal (triangles G) F)
include H h

theorem full_local_root :
    (coveringNumber G : ℝ) + 51/50 * (eta d * Real.sqrt (packingNumber G)) ≤ 𝔼 x, (U x).bill := by
  let f := fun x => (U x).bill - (coveringNumber G : ℝ)
  have hp : ∀ x, 0 ≤ f x := fun x => sub_nonneg.mpr (U x).lower
  have hv : (51/50 : ℝ)^2 * ((packingNumber G : ℝ) / 2) ≤ f (fun _ => true) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (bound3022915 G)
    push_cast at hh
    unfold f
    linarith only [hh,H.constant h,Nat.cast_nonneg (α := ℝ) (packingNumber G)]
  obtain ⟨k,s,g,_,hs,hg,hc⟩ := H.counts
  have hl : LocalSum d (fun x => (U x).bill) := ⟨k,s,g,hs,hg,hc⟩
  have he := sign_test hp (hl.sub_nat (coveringNumber G))
  have hgain : 51/50 * (eta d * Real.sqrt (packingNumber G)) ≤ 𝔼 x, f x := calc
    _ = Real.sqrt ((51/50 : ℝ)^2 * ((packingNumber G : ℝ) / 2)) / (3 ^ d * Real.sqrt (2 ^ d)) := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num),Real.sqrt_div (by positivity),eta]
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hv)
      (by positivity : 0 ≤ (3:ℝ) ^ d * Real.sqrt (2 ^ d))).trans he
  simp only [f,expect_sub_distrib,Fintype.expect_const] at hgain
  linarith only [hgain]

theorem full_local_inside {X : Finset (Fin (Fintype.card V))} (hx : X.card < supportRadius G F)
    (x : Cube (Fintype.card V)) (he : ∀ i, i ∉ X → x i = true) :
    (coveringNumber G : ℝ) + 27/100 * (packingNumber G : ℝ) ≤ (U x).bill := by
  let Y := univ.filter fun v => Fintype.equivFin V v ∈ X
  have hcard : Y.card ≤ X.card := card_le_card_of_injOn (Fintype.equivFin V)
    (fun _ hv => (mem_filter.mp hv).2) (Fintype.equivFin V).injective.injOn
  have hb : ∀ e ∈ occupied F, (∀ v ∈ e, v ∉ Y) → e ∈ (U x).edges := by
    intro e he' hall
    exact H.buys x e he' fun v hv => he _ fun hm => hall v hv (mem_filter.mpr ⟨mem_univ _,hm⟩)
  have hs := h.agreement_unconditional (hcard.trans_lt hx) hb
  have hh := (Nat.cast_le (α := ℝ)).mpr hs
  push_cast at hh
  linarith only [hh,(U x).pays]

theorem full_local_spread :
    (coveringNumber G : ℝ) + 27/25 * (rate d L * supportRadius G F) ≤ 𝔼 x, (U x).bill := by
  by_cases hn : 0 < packingNumber G
  case neg =>
    have hz : supportRadius G F = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact supportRadius_le (X := ∅) (by omega)
    rw [hz,Nat.cast_zero,mul_zero,mul_zero,add_zero]
    exact le_expect univ_nonempty (fun x _ => (U x).lower)
  obtain ⟨hu,hv,hw⟩ := h.supportRadius_bounds hn
  obtain ⟨k,s,g,hk,hs,hg,hc⟩ := H.counts
  have hl : LocalTerms d (L * packingNumber G) (fun x => (25/27:ℝ) * (U x).bill) :=
    ⟨k,s,fun j x => (25/27:ℝ) * (g j x : ℝ),hk,hs,
      fun j x y he => by simp only [hg j x y he],fun x => by simp only [hc x,mul_sum]⟩
  have hx := hl.spread hu (hv.trans hw)
    (t := 25/27 * (coveringNumber G : ℝ))
    (fun x => mul_le_mul_of_nonneg_left (U x).lower (by norm_num))
    (fun _ hX x he => by linarith only [H.full_local_inside h hX x he])
  rw [←mul_expect] at hx
  linarith only [hx]

theorem full_local_gain :
    (coveringNumber G : ℝ) + 51/50 * bonus G F d L ≤ 𝔼 x, (U x).bill := by
  unfold bonus
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 51/50),←max_add_add_left]
  refine max_le (H.full_local_root h) ?_
  have hnn := mul_nonneg (rate_pos d L).le (Nat.cast_nonneg (α := ℝ) (supportRadius G F))
  linarith only [H.full_local_spread h,hnn]

end PaidHeads
end
end Tuza

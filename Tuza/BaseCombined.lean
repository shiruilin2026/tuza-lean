import Tuza.BaseMix

/-! # Interpolating three valid covers without interchanging any of their payments -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]
open ColorPlan.RegularIndex

omit hr [Nonempty V] in
theorem release_prelim :
    2 * coveringNumber G + (singleCount (B ∪ O) + C.release.card) +
      6 * deficit (triangles G) ≤ 6 * packingNumber G := by
  have hs := singleCount_add (B ∪ O)
  have ha := N.partial_cut C hb hm (ColorPlan.structural N.optimal hi)
  have hle : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  rw [deficit_eq N.optimal]
  unfold packingNumber at *
  omega

theorem release_mix (q r : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.openPairs,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i))
    (J : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.openPairs,
      X.SharedClaim K P X.paidSitesAll (X.selectedRule L) (releasedEdges C) i (86 + r i))
    {α μ : ℝ} (ha : 0 ≤ α) (hm' : 0 ≤ μ) (hx : α + μ ≤ 1) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) +
      (∑ i ∈ X.claimPending \ X.openPairs, ((1-α) * q i + α * r i)) +
      (1-μ) * (31/2 * X.openPairs.card) + μ * (22 * X.reserveSites.card) +
      α * (58 * C.release.card) := by
  have hp := N.disp_estimate hb hm X hi hr q H
  have hq := N.release_estimate hb hm X hi hr r J
  have h₁ := min_le_left ((31:ℝ)/2 * X.openPairs.card) ((22:ℝ) * X.reserveSites.card)
  have h₂ := min_le_right ((31:ℝ)/2 * X.openPairs.card) ((22:ℝ) * X.reserveSites.card)
  have hu := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx)
  have hv := mul_le_mul_of_nonneg_left h₂ hm'
  have hw := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (show α ≤ 1 by linarith only [hx,hm']))
  have hy := mul_le_mul_of_nonneg_left hq ha
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hu,hv,hw,hy]

theorem release_comparison (q r : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.openPairs,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i))
    (J : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.openPairs,
      X.SharedClaim K P X.paidSitesAll (X.selectedRule L) (releasedEdges C) i (86 + r i))
    {α μ z : ℝ} (ha : 0 ≤ α) (hm' : 0 ≤ μ) (hx : α + μ ≤ 1)
    (hA : α * 58 ≤ z) (hR : μ * 22 ≤ z) (hP : (1-μ) * (31/2) ≤ z)
    (hQ : ∀ i ∈ X.claimPending \ X.openPairs, (1-α) * q i + α * r i ≤ z) :
    (160 + 2*z) * (coveringNumber G : ℝ) + (128 + 6*z) * (deficit (triangles G) : ℝ) ≤
      (392 + 6*z) * (packingNumber G : ℝ) := by
  have hz : 0 ≤ z := le_trans (by positivity) hA
  have hw := N.release_mix hb hm X hi hr q r H J ha hm' hx
  have hc := sum_le_sum hQ
  rw [sum_const,nsmul_eq_mul] at hc
  have hs := X.reserve_count N.optimal hi
  have ht := card_sdiff_add_card_eq_card X.open_sub
  have he : 2 * coveringNumber G + ((X.claimPending \ X.openPairs).card + X.openPairs.card +
      X.reserveSites.card + C.release.card) + 6 * deficit (triangles G) ≤ 6 * packingNumber G := by
    rw [ht,add_comm X.claimPending.card,hs]
    exact N.release_prelim hb hm hi
  have he' := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at he'
  linarith only [hw,hc,mul_le_mul_of_nonneg_left he' hz,
    mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) X.openPairs.card),
    mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) C.release.card),
    mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) X.reserveSites.card),
    Nat.cast_nonneg (α := ℝ) X.sites.card, Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

end NormalBlocks
end
end Tuza

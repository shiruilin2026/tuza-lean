import Tuza.PaidHeads

/-! # Absolute gains from local counts without a hypothesis on the final coefficient -/
namespace Tuza
open Finset Signs Spread
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {d : ℕ} {L : ℝ}
    {U : Cube (Fintype.card V) → PaidCover (triangles G)}

def bonus (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (d : ℕ) (L : ℝ) :=
  max (eta d * Real.sqrt (packingNumber G)) (Spread.rate d L * supportRadius G F)

namespace PaidHeads
variable (H : PaidHeads F d L U) (h : IsOptimal (triangles G) F)
include H h

theorem root :
    (coveringNumber G : ℝ) + eta d * Real.sqrt (packingNumber G) / 2 ≤ 𝔼 x, (U x).bill := by
  let f := fun x => 2 * (U x).bill - ((2 * coveringNumber G : ℕ) : ℝ)
  have hpos : ∀ x, 0 ≤ f x := by
    intro x
    have ht : (coveringNumber G : ℝ) ≤ (U x).bill := (U x).lower
    simp only [f,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hval : (packingNumber G : ℝ) / 2 ≤ f (fun _ => true) := by
    have ht := (Nat.cast_le (α := ℝ)).mpr (thirteen_fifths G)
    simp only [f,Nat.cast_mul,Nat.cast_ofNat] at ht ⊢
    linarith only [ht,H.constant h,Nat.cast_nonneg (α := ℝ) (packingNumber G)]
  have hsign := Signs.sign_test hpos (H.double_sum.sub_nat (2 * coveringNumber G))
  have hgain : eta d * Real.sqrt (packingNumber G) ≤ 𝔼 x, f x := calc
    _ = Real.sqrt ((packingNumber G : ℝ) / 2) / (3 ^ d * Real.sqrt (2 ^ d)) := by
      rw [Real.sqrt_div (by positivity),eta]
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hval)
      (by positivity : 0 ≤ (3:ℝ) ^ d * Real.sqrt (2 ^ d))).trans hsign
  simp only [f,expect_sub_distrib,Fintype.expect_const,← mul_expect,Nat.cast_mul,Nat.cast_ofNat] at hgain
  linarith only [hgain]

theorem gain :
    (coveringNumber G : ℝ) + bonus G F d L / 2 ≤ 𝔼 x, (U x).bill := by
  have hr := H.root h
  by_cases hn : 0 < packingNumber G
  case neg =>
    have hz : supportRadius G F = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact supportRadius_le (X := ∅) (by omega)
    simpa [bonus,hz,show packingNumber G = 0 by omega] using hr
  obtain ⟨hu,hv,hw⟩ := h.supportRadius_bounds hn
  have hs := H.double_terms.spread hu (hv.trans hw)
    (t := 2 * (coveringNumber G : ℝ))
    (fun x => mul_le_mul_of_nonneg_left (U x).lower (by norm_num))
    (fun _ hx => H.inside h hx)
  rw [← mul_expect] at hs
  unfold bonus
  rcases le_total (eta d * Real.sqrt (packingNumber G))
      (Spread.rate d L * supportRadius G F) with hl|hl
  · rw [max_eq_right hl]
    linarith only [hs]
  rwa [max_eq_left hl]

end PaidHeads
end
end Tuza

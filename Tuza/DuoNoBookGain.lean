import Tuza.DuoNoBookBonus

/-! # Local gains at the 49/20 threshold

The local bill is already integral. Once the basic estimate gives
`20τ ≤ 49ν`, the sign and occurrence arguments apply to that bill
without first doubling it.
-/
namespace Tuza
open Finset Signs Spread
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {d : ℕ} {L : ℝ}
    {U : Cube (Fintype.card V) → PaidCover (triangles G)}


namespace PaidHeads

variable (H : PaidHeads F d L U) (h : IsOptimal (triangles G) F)
  (ht : 20 * coveringNumber G ≤ 49 * packingNumber G)
include H h ht

theorem sharp_root :
    (coveringNumber G : ℝ) + eta d * Real.sqrt (packingNumber G) ≤ 𝔼 x, (U x).bill := by
  let f := fun x => (U x).bill - (coveringNumber G : ℝ)
  have hp : ∀ x, 0 ≤ f x := fun x => sub_nonneg.mpr (U x).lower
  have hv : (packingNumber G : ℝ) / 2 ≤ f (fun _ => true) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast at hh
    unfold f
    linarith only [hh,H.constant h,Nat.cast_nonneg (α := ℝ) (packingNumber G)]
  obtain ⟨k,s,g,_,hs,hg,hc⟩ := H.counts
  have hl : LocalSum d (fun x => (U x).bill) := ⟨k,s,g,hs,hg,hc⟩
  have he := sign_test hp (hl.sub_nat (coveringNumber G))
  have hgain : eta d * Real.sqrt (packingNumber G) ≤ 𝔼 x, f x := calc
    _ = Real.sqrt ((packingNumber G : ℝ) / 2) / (3 ^ d * Real.sqrt (2 ^ d)) := by
      rw [Real.sqrt_div (by positivity),eta]
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hv)
      (by positivity : 0 ≤ (3:ℝ) ^ d * Real.sqrt (2 ^ d))).trans he
  simp only [f,expect_sub_distrib,Fintype.expect_const] at hgain
  linarith only [hgain]

theorem sharp_inside {X : Finset (Fin (Fintype.card V))} (hx : X.card < supportRadius G F)
    (x : Cube (Fintype.card V)) (he : ∀ i, i ∉ X → x i = true) :
    (coveringNumber G : ℝ) + (packingNumber G : ℝ)/4 ≤ (U x).bill := by
  let Y := univ.filter fun v => Fintype.equivFin V v ∈ X
  have hcard : Y.card ≤ X.card := card_le_card_of_injOn (Fintype.equivFin V)
    (fun _ hv => (mem_filter.mp hv).2) (Fintype.equivFin V).injective.injOn
  have hb : ∀ e ∈ occupied F, (∀ v ∈ e, v ∉ Y) → e ∈ (U x).edges := by
    intro e he' hall
    exact H.buys x e he' fun v hv => he _ fun hm => hall v hv (mem_filter.mpr ⟨mem_univ _,hm⟩)
  have hs := h.agreement_outside (hcard.trans_lt hx) ht hb
  have hh := (Nat.cast_le (α := ℝ)).mpr hs
  push_cast at hh
  linarith only [hh,(U x).pays]

theorem sharp_gain :
    (coveringNumber G : ℝ) + bonus G F d L ≤ 𝔼 x, (U x).bill := by
  have hr := H.sharp_root h ht
  by_cases hn : 0 < packingNumber G
  case neg =>
    have hz : supportRadius G F = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact supportRadius_le (X := ∅) (by omega)
    simpa [bonus,hz,show packingNumber G = 0 by omega] using hr
  obtain ⟨hu,hv,hw⟩ := h.supportRadius_bounds hn
  obtain ⟨k,s,g,hk,hs,hg,hc⟩ := H.counts
  have hl : LocalTerms d (L * packingNumber G) (fun x => (U x).bill) :=
    ⟨k,s,fun j x => (g j x : ℝ),hk,hs,
      fun j x y he => congrArg (Int.cast : ℤ → ℝ) (hg j x y he),hc⟩
  have hx := hl.spread hu (hv.trans hw)
    (t := coveringNumber G) (fun x => (U x).lower) (fun _ hX => H.sharp_inside h ht hX)
  rw [bonus,← max_add_add_left]
  exact max_le hr hx

end PaidHeads
end
end Tuza

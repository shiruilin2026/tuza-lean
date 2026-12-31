import Tuza.FanMoveBudget

/-! # A comparison after the deterministic and cut savings at fans -/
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

theorem moved_price {p : ℝ} (H : X.CanPay X.exceptMoves p) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + (p - 86 * X.exceptMoves.card) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨A,R,hA,hw⟩ := X.with_moves N.optimal hi K H
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hcount := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card X.inside_remaining)
  rw [Nat.cast_add] at hcount
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  unfold ColorPlan.RegularIndex.exceptMoves
  linarith only [hc,hw,hcount,hs]

theorem moved_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.furtherGap := by
  simpa only [add_sub_cancel_left] using
    N.moved_price hb hm X hi hr (X.further_budget N.optimal hi)

theorem moved_criterion (h : X.furtherGap ≤ 14 * C.release.card +
    (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.moved_estimate hb hm X hi hr]

end NormalBlocks
end
end Tuza

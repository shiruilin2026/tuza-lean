import Tuza.Late21Groups

/-! # Quantitative residual criterion including all repeated paired-red classes -/
namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr

theorem paired_bonus21 :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card + 9/2 * X.gGroup21.card ≤
    392 * (packingNumber G : ℝ) + X.remainingDebt21 := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A, R, hA, hl, hw⟩ := X.full_solution21 N.optimal hi P K
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr, Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc, hw, hs]

theorem paired_criterion21 (h :
    X.remainingDebt21 ≤ (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card + 9/2 * X.gGroup21.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.paired_bonus21 hb hm hi X hr]

/-- A sufficient test using only integer counts of the remaining sites. -/
theorem count_paired_criterion21 (hs :
    120 * X.remainder21.card ≤ X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
      16 * X.zSites19.card + 42 * X.dSites19.card + 18 * X.gSites21.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  refine N.paired_criterion21 hb hm hi X hr ?_
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs'
  have hpos : 0 ≤ bonus G (B ∪ O) 21 11 :=
    le_trans (mul_nonneg (eta_pos _).le (Real.sqrt_nonneg _)) (le_max_left _ _)
  rw [X.cardD19,X.cardZ19,X.cardG21]
  linarith only [hs',hpos,X.remaining_bounds.2.2]

theorem no_remainder21 (hs : X.remainder21 = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.count_paired_criterion21 hb hm hi X hr
  simp [hs]

end
end Tuza.NormalBlocks



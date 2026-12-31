import Tuza.RemainingSites

/-! # Removing all credited singles before pricing the remaining contacts -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


theorem choice_upper (i) : X.choicePrice i ≤ 116 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem rem_subset : X.needsWork ⊆ X.further :=
  fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1

include h hi in
theorem remaining_shortfall : X.residualGap ≤ X.shortfall + X.extraCredit := by
  have hA : X.further ⊆ X.otherSites := sdiff_subset
  have hB := X.rem_subset.trans hA
  refine le_trans ?_ (add_le_add le_rfl (X.site_allowance h hi))
  unfold residualGap shortfall
  rw [← inter_eq_right.mpr hA,← inter_eq_right.mpr hB,← sum_ite_mem,← sum_ite_mem,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i ho
  have hp := X.choice_upper i
  by_cases hf : i ∈ X.further
  · by_cases hw : i ∈ X.needsWork
    · simp only [hf,hw,↓reduceIte]
      split_ifs <;> linarith
    simp only [hf,hw,↓reduceIte]
    by_cases hs : X.entry i ∈ C.specialSingles
    · simp only [hs,↓reduceIte]; split_ifs <;> linarith
    by_cases hl : i ∈ X.latentSites
    · simp only [hl,hs,↓reduceIte]; linarith
    simp only [hl,hs,↓reduceIte]
    have hh : X.choicePrice i ≤ 86 := le_of_not_gt fun hgt =>
      hw (mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hs,hl⟩,hgt⟩)
    linarith
  have hw : i ∉ X.needsWork := fun hh => hf (X.rem_subset hh)
  simp only [hf,hw,↓reduceIte]
  split_ifs <;> norm_num

theorem shortfall_limit : X.shortfall ≤ 30 * X.needsWork.card := by
  have hh := sum_le_sum (s := X.needsWork) (f := fun i => X.choicePrice i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.choice_upper i])
  simpa [shortfall,mul_comm] using hh

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)}
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr

theorem remaining_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.shortfall := by
  linarith only [N.ordinary_estimate hb hm X hi hr,X.remaining_shortfall N.optimal hi]

theorem remaining_criterion (h : X.shortfall ≤ 14 * C.release.card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.remaining_estimate hb hm X hi hr]

theorem no_remaining (h : X.needsWork = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.remaining_criterion hb hm X hi hr
  refine le_trans X.shortfall_limit ?_
  rw [h,card_empty,Nat.cast_zero,mul_zero]
  positivity

end NormalBlocks
end
end Tuza

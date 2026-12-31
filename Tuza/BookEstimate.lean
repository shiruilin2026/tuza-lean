import Tuza.BookSelection

/-! # Joint estimate after automatic choice of both book classes -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


theorem pool_upper (i) : X.poolPrice X.pooled i ≤ 116 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem unpaid_smaller : X.unpaid ⊆ (X.outsiders X.pooled) :=
  fun _ hi => (mem_filter.mp hi).1

include h hi in
theorem book_shortfall : X.poolGap X.pooled ≤ X.bookGap + X.extraCredit := by
  have hA : (X.outsiders X.pooled) ⊆ X.otherSites := fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hB := X.unpaid_smaller.trans hA
  refine le_trans ?_ (add_le_add le_rfl (X.site_allowance h hi))
  unfold poolGap bookGap
  rw [← inter_eq_right.mpr hA,← inter_eq_right.mpr hB,← sum_ite_mem,← sum_ite_mem,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i ho
  have hp := X.pool_upper i
  by_cases hf : i ∈ (X.outsiders X.pooled)
  · by_cases hw : i ∈ X.unpaid
    · simp only [hf,hw,↓reduceIte]
      split_ifs <;> linarith
    simp only [hf,hw,↓reduceIte]
    by_cases hs : X.entry i ∈ C.specialSingles
    · simp only [hs,↓reduceIte]; split_ifs <;> linarith
    by_cases hl : i ∈ X.latentSites
    · simp only [hl,hs,↓reduceIte]; linarith
    simp only [hl,hs,↓reduceIte]
    have hh : X.poolPrice X.pooled i ≤ 86 := le_of_not_gt fun hgt =>
      hw (mem_filter.mpr ⟨hf,hs,hl,hgt⟩)
    linarith
  have hw : i ∉ X.unpaid := fun hh => hf (X.unpaid_smaller hh)
  simp only [hf,hw,↓reduceIte]
  split_ifs <;> norm_num

theorem book_limit : X.bookGap ≤ 30 * X.unpaid.card := by
  have hh := sum_le_sum (s := X.unpaid) (f := fun i => X.poolPrice X.pooled i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pool_upper i])
  simpa [bookGap,mul_comm] using hh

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
variable [Nonempty V]

theorem selected_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.chosenY.card ≤
    392 * (packingNumber G : ℝ) + X.bookGap := by
  obtain ⟨long,H⟩ := X.choose_Y
  obtain ⟨L⟩ := X.choose_K
  have ha := N.book_estimate hb hm X hi hr X.chosenY X.chosenK long H L X.pooled_sub X.no_repeat
  have hb' := X.book_shortfall N.optimal hi
  unfold ColorPlan.RegularIndex.pooled at hb'
  linarith only [ha,hb']

theorem selected_criterion (h : X.bookGap ≤ 14 * C.release.card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.chosenY.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.selected_estimate hb hm X hi hr]

theorem no_unpaid (h : X.unpaid = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.selected_criterion hb hm X hi hr
  refine le_trans X.book_limit ?_
  rw [h,card_empty,Nat.cast_zero,mul_zero]
  positivity

end NormalBlocks
end
end Tuza

import Tuza.IndependentTeam

/-! # Joint estimate with the scarce and independent list payments -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def pending := (X.outsiders X.paidSitesAll).filter (fun i =>
    X.entry i ∉ C.specialSingles ∧ i ∉ X.latentSites ∧ 86 < X.poolPrice X.paidSitesAll i)
def pendingGap := ∑ i ∈ X.pending, (X.poolPrice X.paidSitesAll i - 86)

theorem pending_upper (i) : X.poolPrice X.paidSitesAll i ≤ 116 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem pending_smaller : X.pending ⊆ (X.outsiders X.paidSitesAll) :=
  fun _ hi => (mem_filter.mp hi).1

include h hi in
theorem pending_shortfall : X.poolGap X.paidSitesAll ≤ X.pendingGap + X.extraCredit := by
  have hA : (X.outsiders X.paidSitesAll) ⊆ X.otherSites := fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hB := X.pending_smaller.trans hA
  refine le_trans ?_ (add_le_add le_rfl (X.site_allowance h hi))
  unfold poolGap pendingGap
  rw [← inter_eq_right.mpr hA,← inter_eq_right.mpr hB,← sum_ite_mem,← sum_ite_mem,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i ho
  have hp := X.pending_upper i
  by_cases hf : i ∈ (X.outsiders X.paidSitesAll)
  · by_cases hw : i ∈ X.pending
    · simp only [hf,hw,↓reduceIte]
      split_ifs <;> linarith
    simp only [hf,hw,↓reduceIte]
    by_cases hs : X.entry i ∈ C.specialSingles
    · simp only [hs,↓reduceIte]; split_ifs <;> linarith
    by_cases hl : i ∈ X.latentSites
    · simp only [hl,hs,↓reduceIte]; linarith
    simp only [hl,hs,↓reduceIte]
    have hh : X.poolPrice X.paidSitesAll i ≤ 86 := le_of_not_gt fun hgt =>
      hw (mem_filter.mpr ⟨hf,hs,hl,hgt⟩)
    linarith
  have hw : i ∉ X.pending := fun hh => hf (X.pending_smaller hh)
  simp only [hf,hw,↓reduceIte]
  split_ifs <;> norm_num

theorem pending_limit : X.pendingGap ≤ 30 * X.pending.card := by
  have hh := sum_le_sum (s := X.pending) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [pendingGap,mul_comm] using hh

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

theorem pending_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + X.pendingGap := by
  have hw := N.team_estimate hb hm X hi hr X.paidSitesAll (X.poolPrice X.paidSitesAll)
    X.all_sub (fun K P => X.combined_team N.optimal hi P K)
    (fun P i _ => X.contribute_price N.optimal hi P _ i)
  rw [X.all_card,X.main_card] at hw
  simp only [Nat.cast_add] at hw
  have hgap : X.balanceGap X.paidSitesAll (X.poolPrice X.paidSitesAll) ≤ X.pendingGap + X.extraCredit :=
    X.pending_shortfall N.optimal hi
  linarith only [hw,hgap]

theorem pending_criterion (h : X.pendingGap ≤ (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.pending_estimate hb hm X hi hr]

theorem no_pending (h : X.pending = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.pending_criterion hb hm X hi hr
  refine le_trans X.pending_limit ?_
  rw [h,card_empty,Nat.cast_zero,mul_zero]
  positivity

end NormalBlocks
end
end Tuza

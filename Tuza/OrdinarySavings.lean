import Tuza.OrdinaryTotal

/-! # Joint cost of ordinary designations and independent payments (§§14, 22) -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def patternPrice (i : Fin (singleCount F)) : ℝ :=
  if C.Overlapping (X.entry i) then 667/8
  else if C.Designations (X.entry i) ∧ X.Cooperates X.further i then 86 else 116

def choicePrice (i : Fin (singleCount F)) : ℝ := min (X.directPrice i) (X.patternPrice i)

def residualGap := ∑ i ∈ X.further, (X.choicePrice i - 86)

theorem residual_le : X.residualGap ≤ X.furtherGap :=
  sum_le_sum fun i _ => sub_le_sub (min_le_left (X.directPrice i) (X.patternPrice i)) le_rfl

include h hi

theorem choose_price (i : Fin (singleCount F)) : X.CanShare X.further i (X.choicePrice i) := by
  have H := X.lower_price h hi i
  unfold choicePrice
  rcases le_total (X.directPrice i) (X.patternPrice i) with hw|hw
  · rw [min_eq_left hw]
    exact H.share _
  rw [min_eq_right hw]
  unfold patternPrice
  split
  · rename_i hA
    exact (X.overlapping_pay h hA).share _
  split
  · rename_i hd
    exact X.share_designated h hd.1 hd.2
  exact (H.weaken (min_le_left _ _)).share _

theorem wide_price (hw : C.Weak (X.entry i)) (hc : X.Cooperates X.further i)
    (hs : ∀ a x y, X.entry i = tri a x y → C.OrderedLists a x y →
      2 ≤ C.basicSize s(x,y) ∧ (2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y))) :
    X.choicePrice i ≤ 86 := by
  obtain ⟨a,x,y,he,D⟩ := hw.ordered h
  have hh := hs a x y he D
  have ho := D.large h hi hh.1 hh.2
  rw [← he] at ho
  refine le_trans (min_le_right _ _) ?_
  unfold patternPrice
  split
  · norm_num
  rename_i hn
  rw [ite_eq_left (And.intro (ho.resolve_left hn) hc)]

theorem ordinary_savings :
    X.CanPay X.exceptMoves (86 * X.exceptMoves.card + X.residualGap) := by
  have H := X.simultaneous_pay h X.further X.choicePrice (fun i _ => X.choose_price h hi i)
  have hc := (X.grouped_paid h hi).union H
  have hsub : X.groupedFans ⊆ X.exceptMoves := fun _ hs =>
    mem_sdiff.mpr ⟨X.grouped_remaining h hi hs,fun hg =>
      (mem_sdiff.mp (mem_filter.mp hg).1).2 hs⟩
  have heq : X.further = X.exceptMoves \ X.groupedFans := by
    ext i
    simp only [further,otherSites,exceptMoves,mem_sdiff]
    tauto
  rw [heq,union_sdiff_self_eq_union,union_eq_right.mpr hsub] at hc
  refine hc.weaken ?_
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add] at count
  simp only [residualGap,heq,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [count]

end
end Tuza.ColorPlan.RegularIndex

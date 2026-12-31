import Tuza.DemandPayment
import Tuza.FanClasses
import Tuza.JointBudget

/-! # Activated demands outside the repeated-fan and strong classes -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def directCost (i : Fin (singleCount F)) : ℚ :=
  72 * (∑ e ∈ X.entry i, rate (C.partners (X.entry i) e true).card) +
  44 * (∑ e ∈ X.entry i, rate (C.partners (X.entry i) e false).card)

def directPrice (i : Fin (singleCount F)) : ℝ :=
  min 116 (X.directCost i : ℝ)

def otherSites := X.remaining \ X.groupedFans

def gap : ℝ := ∑ i ∈ X.otherSites, (X.directPrice i - 86)

include h
theorem direct_pay (i : Fin (singleCount F)) : X.CanPay {i} (X.directCost i : ℝ) := by
  refine ⟨C.direct (X.entry i),?_,?_⟩
  · intro K b σ c j hj T e k I hd hn
    obtain rfl := mem_singleton.mp hj
    exact direct_hits h.feasible I hd hn
  have hh (b) := direct_mean (C := C) h.feasible (X.entry_single i) b
  have all : 72 * (𝔼 c, ((C.direct (X.entry i) true c).card : ℚ)) +
      44 * (𝔼 c, ((C.direct (X.entry i) false c).card : ℚ)) ≤ X.directCost i :=
    add_le_add (mul_le_mul_of_nonneg_left (hh true) (by norm_num))
      (mul_le_mul_of_nonneg_left (hh false) (by norm_num))
  simpa [Fintype.expect_eq_sum_div_card] using (Rat.cast_le (K := ℝ)).mpr all

include hi
theorem lower_price (i : Fin (singleCount F)) : X.CanPay {i} (X.directPrice i) := by
  unfold directPrice
  rcases le_total 116 (X.directCost i : ℝ) with hle|hle
  · rw [min_eq_left hle]
    simpa using X.canPay_ordinary h hi {i}
  rw [min_eq_right hle]
  exact X.direct_pay h i

theorem direct_budget :
    X.CanPay X.remaining (86 * X.remaining.card + X.gap) := by
  have H := X.canPay_many X.otherSites (fun i => {i}) X.directPrice
    (fun i _ => X.lower_price h hi i)
  have eq : X.otherSites.biUnion (fun i => {i}) = X.otherSites := by ext; simp
  rw [eq] at H
  have hc := (X.grouped_paid h hi).union H
  rw [otherSites,union_sdiff_self_eq_union,union_eq_right.mpr (X.grouped_remaining h hi)] at hc
  refine hc.weaken ?_
  have count := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_eq_card (X.grouped_remaining h hi))
  rw [Nat.cast_add] at count
  simp only [gap,otherSites,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [count]

variable (K : C.BlockKit)

theorem direct_plan :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
          14 * X.freeSites.card + 6 * X.closed.card ≤
       86 * (singleCount F : ℝ) + X.gap + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  simpa only [add_sub_cancel_left] using X.joint_budget h hi K (X.direct_budget h hi)

end
end Tuza.ColorPlan.RegularIndex

import Tuza.Direct16
import Tuza.MultipleJoint

/-! ## §16. Actual permission probabilities

For the two basic contacts on the long arm the two priority denials
use a common permutation. Independent random subsets instead use
different coordinates of the existing draw on contacts. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


open Credits (bit halfPow phi)
open Credits.Priority

abbrev Test16 (V : Type*) := JointDraw V → Coin V → Prop

variable {E H L M : Test16 V}

theorem nonnegative16 (E : Test16 V) : 0 ≤ chance16 E := by
  unfold chance16
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => Credits.bit_nonneg _

theorem monotone16 (h : ∀ w s, E w s → H w s) : chance16 E ≤ chance16 H :=
  expect_le_expect fun w _ => expect_le_expect fun s _ => Credits.bit_le (h w s)

theorem noGate16 (h : ∀ w s, ¬ E w s) : chance16 E = 0 := by
  simp [chance16,h]

def compare16 (f p : Sym2 V) : Test16 V :=
  fun w _ => key w.1 p < key w.1 f

def subset16 (T : Edges V) (Q : Fin 72 → Prop) : Test16 V :=
  fun _ s => Q (s T)

theorem compare_price16 (hne : p ≠ f) : chance16 (compare16 f p) = 1/2 := by
  unfold chance16 compare16
  rw [prod_mean]
  simp only [Fintype.expect_const]
  exact priority_half hne

theorem priority_joint16 (hp : p ≠ f) (hq : q ≠ f) :
    1/3 ≤ chance16 (fun w s => compare16 f p w s ∧ compare16 f q w s) := by
  unfold chance16 compare16
  rw [prod_mean]
  simp only [Fintype.expect_const]
  by_cases hn : p = q
  · subst q
    simp only [and_self,priority_half hp]
    norm_num
  have hr := rank_mean (e := f) ({p,q} : Edges V) (by simp [hp.symm,hq.symm])
  have hc (π : Order V) :
      halfPow (earlier π f {p,q}).card =
      1 - (bit (key π p < key π f) + bit (key π q < key π f))/2 +
        bit (key π p < key π f ∧ key π q < key π f)/4 := by
    by_cases h₁ : key π p < key π f <;> by_cases h₂ : key π q < key π f <;>
      norm_num [earlier,filter_insert,filter_singleton,h₁,h₂,hn,halfPow]
  simp_rw [hc] at hr
  rw [card_pair hn,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← expect_div,
    ← expect_div,expect_add_distrib,priority_half hp,priority_half hq] at hr
  norm_num [phi,halfPow] at hr
  linarith only [hr]

theorem subset_mean16 (T : Edges V) (Q : Fin 72 → Prop) :
    chance16 (subset16 T Q) = (𝔼 t, bit (Q t)) := by
  unfold chance16 subset16
  rw [Fintype.expect_const,draw_mean T (fun t => bit (Q t))]

theorem independent16 (T : Edges V) (Q : Fin 72 → Prop) (H : Test16 V)
    (hH : ∀ w (s t : Coin V), (∀ R, R ≠ T → s R = t R) → H w s = H w t) :
    chance16 (fun w s => subset16 T Q w s ∧ H w s) = chance16 (subset16 T Q) * chance16 H := by
  rw [subset_mean16]
  have hx (w : JointDraw V) : (𝔼 s : Coin V, bit (Q (s T)) * bit (H w s)) =
      (𝔼 t, bit (Q t)) * (𝔼 s, bit (H w s)) :=
    fresh_test T (fun t => bit (Q t)) (fun s => bit (H w s))
      (fun s t h => congrArg bit (hH w s t h))
  simp only [chance16,subset16,bit_inter,hx,← mul_expect]

def jointPrice16 (E H : Test16 V) :=
  18 * chance16 E + 18 * chance16 H - 9 * chance16 (fun w s => E w s ∧ H w s)

theorem joint_swap16 (E H : Test16 V) : jointPrice16 E H = jointPrice16 H E := by
  unfold jointPrice16
  rw [add_comm,show (fun w s => E w s ∧ H w s) = (fun w s => H w s ∧ E w s)
    by ext; exact and_comm]

theorem joint_mono16 (h : ∀ w s, E w s → L w s) (j : ∀ w s, H w s → M w s) :
    jointPrice16 E H ≤ jointPrice16 L M := by
  unfold jointPrice16 chance16
  simp only [mul_expect,← expect_add_distrib,← expect_sub_distrib]
  refine expect_le_expect fun w _ => expect_le_expect fun s _ => ?_
  specialize h w s
  specialize j w s
  by_cases h₁ : E w s <;> by_cases h₂ : H w s <;>
    by_cases h₃ : L w s <;> by_cases h₄ : M w s <;> norm_num [h₁,h₂,h₃,h₄] at *

theorem subset_joint16 (h : chance16 E ≤ 11/24) (j : chance16 H ≤ 1/2)
    (hp : chance16 (fun w s => E w s ∧ H w s) = chance16 E * chance16 H) :
    jointPrice16 E H ≤ 243/16 := by
  have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)
  unfold jointPrice16
  rw [hp]
  linarith only [hh,h,j]


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan

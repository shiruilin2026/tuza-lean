import Tuza.Short19Pre

/-! # Splitting §19 requests between K and §20

Each request is charged on just one side. Even if many different
contacts have the same K recipient, prepayment is made once per single.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {D : Finset (Edges V)}

structure KRequest19 (C : ColorPlan G F) (D : Finset (Edges V)) where
  source : Edges V
  dest : ↥(C.scarceSites ∪ D)
  demand : Sym2 V
  other : Sym2 V
  red : Sym2 V
  joined : C.PriorityJoin source dest.val demand other red

namespace KRequest19
variable (A : J → C.KRequest19 D)

def contact (a : C.KRequest19 D) : Edges V := {a.demand,a.other,a.red}

def scarce := univ.filter fun j => (A j).dest.val ∈ C.scarceSites

def books := univ.filter fun j => (A j).dest.val ∉ C.scarceSites

def pre := (books A).image fun j => (A j).dest.val

def batch (i : scarce A) : C.Short19Request :=
  ⟨(A i).source,⟨(A i).dest.val,(mem_filter.mp i.property).2⟩,
    (A i).demand,(A i).other,(A i).red,(A i).joined⟩

theorem count : (scarce A).card + (books A).card = Fintype.card J := by
  rw [scarce,books,card_filter_add_card_filter_not,card_univ]

theorem due (j : J) (hn : (A j).dest.val ∉ C.scarceSites) :
    (A j).dest.val ∈ D ∧ (A j).dest.val ∈ pre A :=
  ⟨(mem_union.mp (A j).dest.property).resolve_left hn,
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩

theorem Kcost (L : C.KLabels D) :
    (∑ S ∈ D, L.budget (pre A) S) ≤ 86 * D.card + 14/3 * (pre A).card := by
  have H (S : Edges V) : L.budget (pre A) S ≤ 86 + if S ∈ pre A then (14/3 : ℝ) else 0 := by
    unfold KLabels.budget priceK
    split_ifs <;> norm_num
  refine (sum_le_sum (s := D) (fun i _ => H i)).trans ?_
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_comm _ 86,
    mul_comm _ (14/3)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (by norm_num))
  exact fun _ hs => (mem_filter.mp hs).2

/-- Refund the unused part of the uniform 12-unit allowance. Many
requests at the same K site consume one prepayment between them. -/
def refund : ℝ := 12 * (books A).card - 14/3 * (pre A).card

theorem refund_lower : 22/3 * (books A).card ≤ refund A := by
  have hp : ((pre A).card : ℝ) ≤ (books A).card := Nat.cast_le.mpr card_image_le
  unfold refund
  linarith only [hp]

theorem total (L : C.KLabels D) (Y : C.ScarceTable) :
    (∑ S ∈ D, L.budget (pre A) S) + (∑ j, Y.debit19 (batch A) j) ≤
      86 * D.card + (12 * Fintype.card J - refund A) := by
  have hs : (∑ j, Y.debit19 (batch A) j) ≤ 12 * (scarce A).card := by
    simpa [mul_comm] using sum_le_sum (s := univ) (fun j _ => (Y.debit_bounds (batch A) j).2)
  rw [← count A,Nat.cast_add,refund]
  linarith only [hs,Kcost A L]

end KRequest19

end
end Tuza.ColorPlan


import Tuza.MultipleReserveHeadFund

/-! # Replacing the tail allowance by the full cost of a heads giver -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}




variable (q : Fin (singleCount F) → ℝ)

def headPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else if i ∈ X.doubleGivers then 205/2 else X.claimPrice i

include h hi

theorem head_balance :
    X.balanceGap X.paidSitesAll (X.headPrice q) ≤
      (∑ i ∈ X.claimPending, q i) + X.extraCredit + 33/2 * X.doubleGivers.card := by
  have hd := X.double_disjoint h hi X.doubleGivers (Subset.refl _)
  have hR : X.doubleGivers ⊆ X.outsiders X.paidSitesAll := fun _ ht => X.double_out h hi ht
  have hp : X.balanceGap X.paidSitesAll (X.headPrice q) =
      X.balanceGap X.paidSitesAll (X.supplyPrice X.doubleGivers q) +
      67/2 * X.doubleGivers.card := by
    unfold balanceGap
    rw [mul_comm,← nsmul_eq_mul,← sum_const,← inter_eq_right.mpr hR,← sum_ite_mem,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ht : i ∈ X.doubleGivers
    · simp only [supplyPrice,headPrice,mem_inter,hR ht,ht,true_and,disjoint_right.mp hd ht,↓reduceIte]
      norm_num
    simp [supplyPrice,headPrice,ht]
  linarith only [hp,X.supply_balance h hi X.doubleGivers q (Subset.refl _)]

end
end Tuza.ColorPlan.RegularIndex

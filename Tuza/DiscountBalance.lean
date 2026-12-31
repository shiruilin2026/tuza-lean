import Tuza.DiscountLocal

/-! # Sum of provider savings in the first cover -/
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

def discountPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else if i ∈ X.localProviders then 339/4 else X.claimPrice i

include h hi

theorem discount_balance :
    X.balanceGap X.paidSitesAll (X.discountPrice q) ≤
      (∑ i ∈ X.claimPending, q i) + X.extraCredit - 5/4 * X.localProviders.card := by
  have hd := X.provider_disjoint h hi
  have hR : X.localProviders ⊆ X.outsiders X.paidSitesAll := inter_subset_right
  have hp : X.balanceGap X.paidSitesAll (X.discountPrice q) =
      X.balanceGap X.paidSitesAll (X.providerPrice X.localProviders q) +
      49/4 * X.localProviders.card := by
    unfold balanceGap
    rw [mul_comm,← nsmul_eq_mul,← sum_const,← inter_eq_right.mpr hR,← sum_ite_mem,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ht : i ∈ X.localProviders
    · simp only [providerPrice,discountPrice,mem_inter,hR ht,ht,true_and,disjoint_right.mp hd ht,↓reduceIte]
      norm_num
    simp [providerPrice,discountPrice,ht]
  linarith only [hp,X.provider_balance h hi q]

end
end Tuza.ColorPlan.RegularIndex



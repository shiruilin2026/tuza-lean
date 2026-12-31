import Tuza.LocalReceiptDZ

/-! # Debits and credits left after the simultaneous §18–20 selections -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)


def receiptPending := X.localClaimPending \ (X.zSites19 ∪ X.dSites19)
def receiptSavings := X.outsiders X.total19 ∩ X.discountSites
def receiptGap := ∑ i ∈ X.receiptPending, (X.poolPrice X.paidSitesAll i - 86)

theorem receipt_sub : X.receiptPending ⊆ X.residual19 :=
  fun _ hu => mem_sdiff.mpr ⟨X.local_claim_pending_sub (mem_sdiff.mp hu).1,
    fun hd => (mem_sdiff.mp hu).2 (mem_union_right _ hd)⟩

theorem receipt_bounds :
    0 ≤ X.receiptGap ∧ X.receiptGap ≤ X.gap19 ∧
    X.receiptGap ≤ X.localClaimGap ∧ X.receiptGap ≤ 30 * X.receiptPending.card := by
  have hh (i) (hi : i ∈ X.pagePending) : 0 ≤ X.poolPrice X.paidSitesAll i - 86 :=
    sub_nonneg.mpr (mem_filter.mp (X.page_pending_sub hi)).2.2.2.le
  refine ⟨sum_nonneg fun i hi => hh i (X.local_claim_pending_sub (mem_sdiff.mp hi).1),
    sum_le_sum_of_subset_of_nonneg X.receipt_sub (fun i hi _ => hh i (mem_sdiff.mp hi).1),
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hh i (X.local_claim_pending_sub hi)),?_⟩
  have hm := sum_le_sum (s := X.receiptPending) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [receiptGap,mul_comm] using hm

theorem receipt_selected (hu : i ∈ X.pending) : 86 ≤ X.localClaimPrice i := by
  have hl := (mem_filter.mp hu).2.2.2.le
  have hp : 86 ≤ X.pagePrice i := by
    unfold pagePrice
    split
    · exact le_min le_rfl hl
    exact hl
  unfold localClaimPrice
  split
  · exact le_min le_rfl hp
  exact hp

theorem receipt_decrease :
    X.balanceGap X.total19 X.jointPrice + 10 * X.receiptSavings.card ≤
    X.balanceGap X.paidSitesAll X.localClaimPrice - (X.localClaimGap - X.receiptGap) := by
  let A := X.zSites19 ∪ X.dSites19
  have hA : A ⊆ X.pending := union_subset X.zSub19 (X.dSub19.trans X.page_pending_sub)
  have hs := hA.trans X.pending_smaller
  have hc : X.balanceGap X.total19 X.jointPrice + 10 * X.receiptSavings.card =
      X.balanceGap X.total19 X.localClaimPrice := by
    have he : 10 * (X.receiptSavings.card : ℝ) =
        ∑ i ∈ X.outsiders X.total19, if i ∈ X.discountSites then (10:ℝ) else 0 := by
      rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_comm]; rfl
    rw [he,balanceGap,balanceGap,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold jointPrice; ring
  rw [hc,balanceGap,balanceGap,X.otherSites19,sum_sdiff_eq_sub hs]
  refine sub_le_sub_left ?_ _
  have he : X.localClaimGap - X.receiptGap =
      ∑ i ∈ X.localClaimPending ∩ A, (X.poolPrice X.paidSitesAll i - 86) := by
    unfold localClaimGap receiptGap receiptPending
    rw [← sum_sdiff_eq_sub (sdiff_subset (s := X.localClaimPending) (t := A))]
    exact sum_congr (by ext i; simp only [A,mem_sdiff,mem_inter]; tauto) fun _ _ => rfl
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := X.localClaimPending ∩ A) inter_subset_right
    (fun i hu _ => sub_nonneg.mpr (X.receipt_selected (hA hu))))
  refine sum_le_sum fun i hi => ?_
  have hu := (mem_inter.mp hi).1
  rw [localClaimPrice,ite_eq_right (mem_filter.mp hu).2,pagePrice,
    ite_eq_right (mem_filter.mp (X.local_claim_pending_sub hu)).2]

include h hi in
theorem receipt_shortfall :
    X.balanceGap X.total19 X.jointPrice + 10 * X.receiptSavings.card ≤
      X.extraCredit + X.receiptGap := by
  linarith only [X.receipt_decrease,X.local_claim_shortfall h hi]

end
end Tuza.ColorPlan.RegularIndex


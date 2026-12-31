import Tuza.ReceiptMixed
import Tuza.Late21Boundary

/-! # Residual payments after incorporating the late classes with the ticket ledger -/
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


variable (E : Finset (Edges V))

def allClients := X.zSites19 ∪ X.dSites19 ∪ (X.residual19.filter fun i => X.entry i ∈ E)
def openClaims := X.localClaimPending \ X.allClients E
def discounted := X.outsiders (X.totalAfter21 E) ∩ X.discountSites
def openClaimsGap := ∑ i ∈ X.openClaims E, (X.poolPrice X.paidSitesAll i - 86)

theorem openClaims_after : X.openClaims E ⊆ X.after21 E := by
  intro i hu
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hu
  have hh := X.receipt_sub (mem_sdiff.mpr ⟨hm,fun hc => hn (mem_union_left _ hc)⟩)
  exact mem_filter.mpr ⟨hh,fun he => hn (mem_union_right _ (mem_filter.mpr ⟨hh,he⟩))⟩

theorem openClaims_bounds :
    0 ≤ X.openClaimsGap E ∧ X.openClaimsGap E ≤ X.debt21 E ∧
    X.openClaimsGap E ≤ X.receiptGap ∧ X.openClaimsGap E ≤ 30 * (X.openClaims E).card := by
  have hh (i) (hi : i ∈ X.pagePending) : 0 ≤ X.poolPrice X.paidSitesAll i - 86 :=
    sub_nonneg.mpr (mem_filter.mp (X.page_pending_sub hi)).2.2.2.le
  have hc : X.openClaims E ⊆ X.receiptPending := fun i hu =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,fun ha => (mem_sdiff.mp hu).2 (mem_union_left _ ha)⟩
  refine ⟨sum_nonneg fun i hi => hh i (X.local_claim_pending_sub (mem_sdiff.mp hi).1),
    sum_le_sum_of_subset_of_nonneg (X.openClaims_after E)
      (fun i hi _ => hh i (mem_sdiff.mp (mem_filter.mp hi).1).1),
    sum_le_sum_of_subset_of_nonneg hc
      (fun i hi _ => hh i (X.local_claim_pending_sub (mem_sdiff.mp hi).1)),?_⟩
  have hm := sum_le_sum (s := X.openClaims E) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [openClaimsGap,mul_comm] using hm

variable (he : E ⊆ X.residual19.image X.entry)
include he

theorem late_unselected :
    X.outsiders (X.totalAfter21 E) = X.outsiders X.paidSitesAll \ X.allClients E := by
  rw [X.otherAfter21,X.otherSites19]
  ext i
  have hh (ht : X.entry i ∈ E) : i ∈ X.residual19 := by
    obtain ⟨j,hj,hij⟩ := mem_image.mp (he ht)
    rwa [← X.entry.injective hij]
  simp only [allClients,mem_sdiff,mem_union,mem_filter]
  tauto

theorem openClaims_decrease :
    X.balanceGap (X.totalAfter21 E) X.jointPrice + 10 * (X.discounted E).card ≤
    X.balanceGap X.paidSitesAll X.localClaimPrice - (X.localClaimGap - X.openClaimsGap E) := by
  let A := X.allClients E
  have hA : A ⊆ X.pending := union_subset
    (union_subset X.zSub19 (X.dSub19.trans X.page_pending_sub))
    ((filter_subset _ _).trans (sdiff_subset.trans X.page_pending_sub))
  have hs := hA.trans X.pending_smaller
  have hc : X.balanceGap (X.totalAfter21 E) X.jointPrice + 10 * (X.discounted E).card =
      X.balanceGap (X.totalAfter21 E) X.localClaimPrice := by
    have he : 10 * ((X.discounted E).card : ℝ) =
        ∑ i ∈ X.outsiders (X.totalAfter21 E), if i ∈ X.discountSites then (10:ℝ) else 0 := by
      rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_comm]; rfl
    rw [he,balanceGap,balanceGap,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold jointPrice; ring
  rw [hc,balanceGap,balanceGap,X.late_unselected E he,sum_sdiff_eq_sub hs]
  refine sub_le_sub_left ?_ _
  have he : X.localClaimGap - X.openClaimsGap E =
      ∑ i ∈ X.localClaimPending ∩ A, (X.poolPrice X.paidSitesAll i - 86) := by
    unfold localClaimGap openClaimsGap openClaims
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
theorem openClaims_shortfall :
    X.balanceGap (X.totalAfter21 E) X.jointPrice + 10 * (X.discounted E).card ≤
      X.extraCredit + X.openClaimsGap E := by
  linarith only [X.openClaims_decrease E he,X.local_claim_shortfall h hi]

end
end Tuza.ColorPlan.RegularIndex


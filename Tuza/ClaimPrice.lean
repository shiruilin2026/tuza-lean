import Tuza.CareEstimate

/-! # Removing the sites within their joint ticket allowance -/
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


def Affordable (i : Fin (singleCount F)) :=
  ∀ (K : C.BlockKit) (P : X.Plans) (L : C.KLabels X.shortMembers),
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 86

def claimPrice (i : Fin (singleCount F)) :=
  if X.Affordable i then min 86 (X.pagePrice i)
  else X.pagePrice i

def claimPending := X.pagePending.filter fun i => ¬ X.Affordable i
def claimGap := ∑ i ∈ X.claimPending, (X.poolPrice X.paidSitesAll i - 86)

theorem claim_pending_sub : X.claimPending ⊆ X.pagePending := filter_subset _ _

theorem claim_price_le (i) : X.claimPrice i ≤ X.pagePrice i := by
  unfold claimPrice
  split
  · exact min_le_right _ _
  exact le_rfl

theorem claim_price_cap (H : X.Affordable i) : X.claimPrice i ≤ 86 := by
  rw [claimPrice,ite_eq_left H]
  exact min_le_left _ _

theorem claim_le_pending : X.claimGap ≤ X.pageGap := by
  refine sum_le_sum_of_subset_of_nonneg X.claim_pending_sub ?_
  intro i hi _
  exact sub_nonneg.mpr (mem_filter.mp (mem_filter.mp hi).1).2.2.2.le

theorem claim_limit : X.claimGap ≤ 30 * X.claimPending.card := by
  have hh := sum_le_sum (s := X.claimPending) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [claimGap,mul_comm] using hh

theorem claim_difference :
    X.pageGap - X.claimGap ≤ X.balanceGap X.paidSitesAll X.pagePrice - X.balanceGap X.paidSitesAll X.claimPrice := by
  rw [pageGap,claimGap,← sum_sdiff_eq_sub X.claim_pending_sub,balanceGap,balanceGap,← sum_sub_distrib]
  have hsub : X.pagePending \ X.claimPending ⊆ X.outsiders X.paidSitesAll :=
    sdiff_subset.trans (X.page_pending_sub.trans X.pending_smaller)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sub_nonneg.mpr (sub_le_sub (X.claim_price_le i) le_rfl)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  have ha : X.Affordable i := by_contra fun he => hn (mem_filter.mpr ⟨hu,he⟩)
  have he : X.pagePrice i = X.poolPrice X.paidSitesAll i := by
    rw [pagePrice,ite_eq_right (mem_filter.mp hu).2]
  linarith only [X.claim_price_cap ha,he]


include h hi

theorem claim_prices (K : C.BlockKit) (L : C.KLabels X.shortMembers)
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (X.claimPrice i) := by
  have hp := X.claim_mark K P X.paidSitesAll (X.selectedRule L)
    (X.mark_of_page P X.paidSitesAll K (X.selectedRule L) (X.selected_prices h hi P L hu))
  unfold claimPrice
  split
  · rename_i ha
    rcases le_total (86:ℝ) (X.pagePrice i) with h|h
    · rw [min_eq_left h]
      exact ha K P L
    rwa [min_eq_right h]
  exact hp

theorem claim_shortfall :
    X.balanceGap X.paidSitesAll X.claimPrice ≤ X.claimGap + X.extraCredit := by
  linarith only [X.page_shortfall h hi,X.claim_difference]

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr


variable [Nonempty V]

theorem claim_estimate :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + X.claimGap := by
  have hp := N.marked_total hb hm X hi hr X.claimPrice
    (fun K P L _ => X.claim_prices N.optimal hi P K L)
  linarith only [hp,X.claim_shortfall N.optimal hi]

theorem claim_criterion (h : X.claimGap ≤ (X.sites.card : ℝ)/4 +
    6 * X.moveSites.card + 3/2 * X.fanMembers.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.claim_estimate hb hm X hi hr]

theorem no_claim_pending (h : X.claimPending = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.claim_criterion hb hm X hi hr
  refine le_trans X.claim_limit ?_
  rw [h,card_empty,Nat.cast_zero,mul_zero]
  positivity

end NormalBlocks
end
end Tuza


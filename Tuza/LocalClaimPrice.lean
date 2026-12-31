import Tuza.LocalizeClaim
import Tuza.ClaimObstruction

/-! # The cost of claims still requiring a local payment -/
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


def LocalAffordable (i : Fin (singleCount F)) :=
  ∀ (K : C.BlockKit) (P : X.Plans) (L : C.KLabels X.shortMembers),
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule L) i 86

def localClaimPrice (i : Fin (singleCount F)) :=
  if X.LocalAffordable i then min 86 (X.pagePrice i)
  else X.pagePrice i

def localClaimPending := X.pagePending.filter fun i => ¬ X.LocalAffordable i
def localClaimGap := ∑ i ∈ X.localClaimPending, (X.poolPrice X.paidSitesAll i - 86)

theorem local_claim_pending_sub : X.localClaimPending ⊆ X.pagePending := filter_subset _ _

theorem local_claim_price_le (i) : X.localClaimPrice i ≤ X.pagePrice i := by
  unfold localClaimPrice
  split
  · exact min_le_right _ _
  exact le_rfl

theorem local_claim_price_cap (H : X.LocalAffordable i) : X.localClaimPrice i ≤ 86 := by
  rw [localClaimPrice,ite_eq_left H]
  exact min_le_left _ _

theorem local_claim_le_pending : X.localClaimGap ≤ X.pageGap := by
  refine sum_le_sum_of_subset_of_nonneg X.local_claim_pending_sub ?_
  intro i hi _
  exact sub_nonneg.mpr (mem_filter.mp (mem_filter.mp hi).1).2.2.2.le

theorem local_claim_limit : X.localClaimGap ≤ 30 * X.localClaimPending.card := by
  have hh := sum_le_sum (s := X.localClaimPending) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [localClaimGap,mul_comm] using hh

theorem local_claim_difference :
    X.pageGap - X.localClaimGap ≤ X.balanceGap X.paidSitesAll X.pagePrice - X.balanceGap X.paidSitesAll X.localClaimPrice := by
  rw [pageGap,localClaimGap,← sum_sdiff_eq_sub X.local_claim_pending_sub,balanceGap,balanceGap,← sum_sub_distrib]
  have hsub : X.pagePending \ X.localClaimPending ⊆ X.outsiders X.paidSitesAll :=
    sdiff_subset.trans (X.page_pending_sub.trans X.pending_smaller)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sub_nonneg.mpr (sub_le_sub (X.local_claim_price_le i) le_rfl)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  have ha : X.LocalAffordable i := by_contra fun he => hn (mem_filter.mpr ⟨hu,he⟩)
  have he : X.pagePrice i = X.poolPrice X.paidSitesAll i := by
    rw [pagePrice,ite_eq_right (mem_filter.mp hu).2]
  linarith only [X.local_claim_price_cap ha,he]


include h hi

theorem local_claim_prices (K : C.BlockKit) (L : C.KLabels X.shortMembers)
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule L) i (X.localClaimPrice i) := by
  have hp := X.local_claim_page P K X.paidSitesAll (X.selectedRule L)
    ((X.selected_prices_local h hi P L hu).relax le_rfl le_rfl (by norm_num))
  unfold localClaimPrice
  split
  · rename_i ha
    rcases le_total (86:ℝ) (X.pagePrice i) with h|h
    · rw [min_eq_left h]
      exact ha K P L
    rwa [min_eq_right h]
  exact hp

theorem local_claim_shortfall :
    X.balanceGap X.paidSitesAll X.localClaimPrice ≤ X.localClaimGap + X.extraCredit := by
  linarith only [X.page_shortfall h hi,X.local_claim_difference]

omit hi in
theorem local_claim_cases (hu : i ∈ X.localClaimPending) :
    i ∈ X.claimPending ∨ 21 < (contactVertices G (X.entry i)).card := by
  by_cases hn : (contactVertices G (X.entry i)).card ≤ 21
  · refine .inl (mem_filter.mpr ⟨(mem_filter.mp hu).1,fun ha => (mem_filter.mp hu).2 ?_⟩)
    exact fun K P L => X.localize_claim h P K _ _ (ha K P L) hn
  exact .inr (Nat.lt_of_not_ge hn)

theorem local_claim_obstruction (hu : i ∈ X.localClaimPending) :
    X.ClaimObstruction i ∨ 21 < (contactVertices G (X.entry i)).card :=
  (X.local_claim_cases h hu).imp_left (X.claim_obstruction h hi)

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

omit hr in
theorem local_claim_remainder :
    PaperBills G (B ∪ O) (X.localClaimGap - (X.sites.card : ℝ)/4 -
      6 * X.moveSites.card - 3/2 * X.fanMembers.card -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  refine (N.local_claim_bills hb hm X hi X.localClaimPrice
    (fun P K L _ => X.local_claim_prices N.optimal hi P K L)).mono ?_
  linarith only [X.local_claim_shortfall N.optimal hi]

omit hr in
theorem local_claim_criterion (h : X.localClaimGap ≤ (X.sites.card : ℝ)/4 +
    6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 := by
  exact (N.local_claim_remainder hb hm X hi).mono (by linarith only [h])

theorem no_local_pending (h : X.localClaimPending = ∅) :
    PaperBills G (B ∪ O) 0 := by
  refine N.local_claim_criterion hb hm X hi ?_
  have hd := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hd
  refine le_trans X.local_claim_limit ?_
  rw [h,card_empty,Nat.cast_zero,mul_zero]
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hd))

end NormalBlocks
end
end Tuza


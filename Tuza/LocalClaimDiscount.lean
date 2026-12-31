import Tuza.LocalClaimTips
import Tuza.LocalizedBills

/-! # Combining the outside ticket and anchor savings on the same draw -/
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


def discountSites := X.pagePending \ X.costlyPages
def jointPrice (i : Fin (singleCount F)) : ℝ :=
  X.localClaimPrice i - if i ∈ X.discountSites then 10 else 0

theorem claim_costly_sub : X.localClaimPending ⊆ X.costlyPages := by
  intro i hu
  obtain ⟨hp,hn⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨hp,fun hc => hn ?_⟩
  intro K P L
  exact X.local_claim_page P K _ _ ((hc P L).relax (by norm_num) le_rfl le_rfl)

theorem discount_price (hu : i ∈ X.discountSites) :
    X.localClaimPrice i = 86 ∧ X.cheapPage i := by
  obtain ⟨hp,hc⟩ := mem_sdiff.mp hu
  have he : X.cheapPage i := by_contra fun hh => hc (mem_filter.mpr ⟨hp,hh⟩)
  have ha : X.LocalAffordable i := fun K P L =>
    X.local_claim_page P K _ _ ((he P L).relax (by norm_num) le_rfl le_rfl)
  have hl := (mem_filter.mp (X.page_pending_sub hp)).2.2.2
  refine ⟨?_,he⟩
  rw [localClaimPrice,ite_eq_left ha,pagePrice,ite_eq_right (mem_filter.mp hp).2,min_eq_left hl.le]

theorem local_discount_balance :
    X.balanceGap X.paidSitesAll X.jointPrice =
    X.balanceGap X.paidSitesAll X.localClaimPrice - 10 * X.discountSites.card := by
  have hs : X.discountSites ⊆ X.outsiders X.paidSitesAll :=
    sdiff_subset.trans (X.page_pending_sub.trans X.pending_smaller)
  have hsum : (∑ i ∈ X.outsiders X.paidSitesAll, if i ∈ X.discountSites then (10:ℝ) else 0) =
      10 * X.discountSites.card := by
    rw [sum_ite_mem,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_comm]
  rw [balanceGap,balanceGap,← hsum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold jointPrice; ring

include h hi

theorem joint_prices (K : C.BlockKit) (L : C.KLabels X.shortMembers)
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule L) i (X.jointPrice i) := by
  unfold jointPrice
  by_cases hd : i ∈ X.discountSites
  · obtain ⟨he,hc⟩ := X.discount_price hd
    rw [ite_eq_left hd,he,show (86:ℝ) - 10 = 76 by norm_num]
    exact X.local_claim_page P K _ _ (hc P L)
  rw [ite_eq_right hd,sub_zero]
  exact X.local_claim_prices h hi P K L hu

theorem local_claim_near (hu : i ∈ X.localClaimPending) :
    NearAnchor G (X.entry i) ∧
      (X.ClaimObstruction i ∨ ∃ e ∈ X.entry i, 8 ≤ ((triangles G).filter (e ∈ ·)).card) := by
  refine ⟨X.costly_near h hi (X.claim_costly_sub hu),?_⟩
  rcases X.local_claim_obstruction h hi hu with ho|hb
  · exact .inl ho
  right
  by_contra hn
  push Not at hn
  exact hb.not_ge (contact_vertices_seven
    ((h.feasible.valid _ (X.entry_single i)).subset (mem_singleton_self _)) fun e he =>
      Nat.le_of_lt_succ (hn e he))

omit hi in
theorem claim_eq_of_seven
    (hm : ∀ i ∈ X.costlyPages, ∀ e ∈ X.entry i, ((triangles G).filter (e ∈ ·)).card ≤ 7) :
    X.localClaimPending = X.claimPending := by
  ext i
  constructor
  · intro hu
    exact (X.local_claim_cases h hu).resolve_right (not_lt_of_ge (contact_vertices_seven
      ((h.feasible.valid _ (X.entry_single i)).subset (mem_singleton_self _))
      (hm i (X.claim_costly_sub hu))))
  intro hu
  refine mem_filter.mpr ⟨X.claim_pending_sub hu,fun ha => (mem_filter.mp hu).2 ?_⟩
  exact fun K P L => (ha K P L).forget

end
end Tuza.ColorPlan.RegularIndex


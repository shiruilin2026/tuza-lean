import Tuza.AnchorNeighborhood
import Tuza.AnchorBills

/-! # Localizing the remaining payments to a packing near anchoring triangles -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


def anchorRegion (G : SimpleGraph V) := (triangles G).filter (NearAnchor G)

namespace ColorPlan.RegularIndex
variable {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i : Fin (singleCount F)} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def cheapPage (i : Fin (singleCount F)) : Prop :=
  ∀ P (L : C.KLabels X.shortMembers), X.LocalPageBill P X.paidSitesAll (X.selectedRule L) i 76 21 2

def costlyPages := X.pagePending.filter fun i => ¬X.cheapPage i

def localizedPrice (i : Fin (singleCount F)) : ℝ :=
  X.noBookPrice i + if i ∈ X.costlyPages then X.poolPrice X.paidSitesAll i - 76 else 0

theorem costly_pages_sub : X.costlyPages ⊆ X.pagePending := filter_subset _ _

include h hi

theorem costly_near (hu : i ∈ X.costlyPages) : NearAnchor G (X.entry i) := by
  by_contra hn
  apply (mem_filter.mp hu).2
  intro P L
  exact (X.far_anchor_local h hi hn P _ _ (X.costly_pages_sub hu)).relax le_rfl (by decide) (by norm_num)

theorem costly_count : X.costlyPages.card ≤ nu (anchorRegion G) := by
  have hp : IsPacking (anchorRegion G) (X.costlyPages.image X.entry) := by
    constructor
    · intro S hs
      obtain ⟨i,hu,rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨(h.feasible.valid _ (X.entry_single i)).subset (mem_singleton_self _),
        X.costly_near h hi hu⟩
    intro S hs T ht hne
    obtain ⟨i,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hv,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mpr fun _ he he' => hne (congrArg _ (X.away h he he'))
  simpa only [card_image_of_injective _ X.entry.injective] using hp.card_le

theorem localized_prices (P : X.Plans) (L : C.KLabels X.shortMembers)
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalPageBill P X.paidSitesAll (X.selectedRule L) i (X.localizedPrice i) 21 2 := by
  rw [localizedPrice,noBookPrice]
  have hb := (X.selected_prices_local h hi P L hu).relax le_rfl le_rfl (by norm_num : (1:ℝ) ≤ 2)
  by_cases hp : i ∈ X.pagePending
  · rw [ite_eq_left hp]
    by_cases hc : i ∈ X.costlyPages
    · rw [ite_eq_left hc,add_sub_cancel]
      rwa [pagePrice,ite_eq_right (mem_filter.mp hp).2] at hb
    have he : X.cheapPage i := by_contra fun hh => hc (mem_filter.mpr ⟨hp,hh⟩)
    rw [ite_eq_right hc,add_zero]
    exact he P L
  rw [ite_eq_right hp,ite_eq_right (mt (fun hh => X.costly_pages_sub hh) hp),add_zero]
  exact hb


def localExcess := ∑ i ∈ X.costlyPages, (X.poolPrice X.paidSitesAll i - 76)

omit h hi in
theorem local_excess_bound : X.localExcess ≤ 40 * X.costlyPages.card := by
  have hh := sum_le_sum (s := X.costlyPages) (f := fun i => X.poolPrice X.paidSitesAll i - 76)
    (g := fun _ => (40:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [localExcess,mul_comm] using hh

theorem local_shortfall :
    X.balanceGap X.paidSitesAll X.localizedPrice + 10 * X.pagePending.card ≤
      X.extraCredit + X.localExcess := by
  have ha := X.costly_pages_sub.trans (X.page_pending_sub.trans X.pending_smaller)
  have he : X.balanceGap X.paidSitesAll X.localizedPrice =
      X.balanceGap X.paidSitesAll X.noBookPrice + X.localExcess := by
    rw [balanceGap,balanceGap,localExcess,← inter_eq_right.mpr ha,← sum_ite_mem,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold localizedPrice; ring
  rw [he,add_right_comm]
  exact add_le_add (X.no_book_shortfall h hi) le_rfl

end ColorPlan.RegularIndex
end
end Tuza

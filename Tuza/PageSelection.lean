import Tuza.PageTeam
import Tuza.PageBudget
import Tuza.PendingCases

/-! # Adding independent purchases to the page and priority draws -/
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
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


def selectedRule (L : C.KLabels X.shortMembers) (w : JointDraw V) : GroupLaw V :=
  fun S e f r => S ∈ X.mainGroup ∧ X.allRule L w S e f r

def pagePrice (i : Fin (singleCount F)) :=
  if X.KeptPatterns i then min 86 (X.poolPrice X.paidSitesAll i)
  else X.poolPrice X.paidSitesAll i

def pagePending := X.pending.filter fun i => ¬ X.KeptPatterns i
def pageGap := ∑ i ∈ X.pagePending, (X.poolPrice X.paidSitesAll i - 86)

theorem page_pending_sub : X.pagePending ⊆ X.pending := filter_subset _ _

theorem page_price_le (i) : X.pagePrice i ≤ X.poolPrice X.paidSitesAll i := by
  unfold pagePrice
  split
  · exact min_le_right _ _
  exact le_rfl

theorem page_price_cap (H : X.KeptPatterns i) : X.pagePrice i ≤ 86 := by
  rw [pagePrice,ite_eq_left H]
  exact min_le_left _ _

theorem page_le_pending : X.pageGap ≤ X.pendingGap := by
  refine sum_le_sum_of_subset_of_nonneg X.page_pending_sub ?_
  intro i hi _
  exact sub_nonneg.mpr (mem_filter.mp hi).2.2.2.le

theorem page_limit : X.pageGap ≤ 30 * X.pagePending.card := by
  have hh := sum_le_sum (s := X.pagePending) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [pageGap,mul_comm] using hh

theorem page_difference :
    X.pendingGap - X.pageGap ≤ X.poolGap X.paidSitesAll - X.balanceGap X.paidSitesAll X.pagePrice := by
  rw [pendingGap,pageGap,← sum_sdiff_eq_sub X.page_pending_sub,poolGap,balanceGap,← sum_sub_distrib]
  have hsub : X.pending \ X.pagePending ⊆ X.outsiders X.paidSitesAll :=
    sdiff_subset.trans X.pending_smaller
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sub_nonneg.mpr (sub_le_sub (X.page_price_le i) le_rfl)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  have ha : X.KeptPatterns i := by_contra fun he => hn (mem_filter.mpr ⟨hu,he⟩)
  linarith only [X.page_price_cap ha]

include h

theorem all_safe (L : C.KLabels X.shortMembers) (hi' : i ∈ X.outsiders X.paidSitesAll) :
    X.FullOffer X.paidSitesAll (X.selectedRule L) i := by
  have hm : i ∈ X.outsiders X.mainGroup :=
    mem_filter.mpr ⟨(mem_filter.mp hi').1,fun hh => (mem_filter.mp hi').2 (mem_union_left _ hh)⟩
  intro e T A ht
  refine (X.safe_draw h L hm A ht).trans ?_
  refine expect_le_expect fun w _ => ?_
  have hh : X.Delegates X.paidSitesAll (X.selectedRule L w) i T →
      X.Delegates X.mainGroup (X.allRule L w) i T := by
    rintro ⟨S,_,f,g,r,J,he,hs,hL⟩
    exact ⟨S,hs,f,g,r,J,he,hL⟩
  unfold bit
  split_ifs <;> norm_num
  tauto

include hi

theorem selected_prices (L : C.KLabels X.shortMembers)
    (hi' : i ∈ X.outsiders X.paidSitesAll) :
    X.PageBill P X.paidSitesAll (X.selectedRule L) i (X.pagePrice i) := by
  have hb := X.page_constant P _ (X.selectedRule L) (X.contribute_price h hi P X.paidSitesAll i)
  unfold pagePrice
  split
  · rename_i he
    rcases le_total (86:ℝ) (X.poolPrice X.paidSitesAll i) with hl|hl
    · rw [min_eq_left hl]
      exact X.page_ordinary h hi P _ _ he (X.all_safe h L hi')
    rwa [min_eq_right hl]
  exact hb

theorem combined_pages [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.PageTeam P K X.paidSitesAll (X.selectedRule L)
      (169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
        86 * X.shortMembers.card) + 86 * X.independentSites.card) := by
  obtain ⟨q,hq,hA⟩ := X.main_pages h hi P K L
  refine ⟨fun w => q w + 86 * X.independentSites.card,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add hq le_rfl
  intro w
  have H : X.Team K P X.mainGroup (X.selectedRule L w) (q w) := by
    obtain ⟨A,Q,hp,hR⟩ := hA w
    refine ⟨A,Q,hp,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.union_team h P K H (X.independent_team h hi P K)
    (fun _ _ _ _ _ _ _ h => h)
  simp only [or_false] at H'
  exact H'

theorem page_shortfall : X.balanceGap X.paidSitesAll X.pagePrice ≤ X.pageGap + X.extraCredit := by
  linarith only [X.pending_shortfall h hi,X.page_difference]

end
end Tuza.ColorPlan.RegularIndex

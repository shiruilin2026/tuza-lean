import Tuza.Short19Selection

/-! # Disjoint client selection, and the remaining gap after their transfers -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

def dSites19 := X.pagePending.filter fun i => Nonempty (C.D19Site (X.entry i))
def zSites19 := (X.pending \ X.dSites19).filter fun i => Nonempty (C.Z19Site (X.entry i))

def dGroup19 := X.dSites19.image X.entry
def zGroup19 := X.zSites19.image X.entry
def total19 := X.paidSitesAll ∪ (X.zGroup19 ∪ X.dGroup19)

def gap19 := ∑ i ∈ X.pagePending \ X.dSites19, (X.poolPrice X.paidSitesAll i - 86)

theorem dSub19 : X.dSites19 ⊆ X.pagePending := filter_subset _ _
theorem zSub19 : X.zSites19 ⊆ X.pending := (filter_subset _ _).trans sdiff_subset

theorem groupSub19 :
    X.zGroup19 ∪ X.dGroup19 ⊆ (X.outsiders X.paidSitesAll).image X.entry := by
  rw [zGroup19,dGroup19,← image_union]
  exact image_mono X.entry ((union_subset X.zSub19 (X.dSub19.trans X.page_pending_sub)).trans
    X.pending_smaller)

theorem sub19 : X.total19 ⊆ X.further.image X.entry :=
  union_subset X.all_sub (X.groupSub19.trans (image_mono X.entry (filter_subset _ _)))

theorem outside19 : Disjoint X.paidSitesAll (X.zGroup19 ∪ X.dGroup19) := by
  refine disjoint_left.mpr fun S hs hh => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (X.groupSub19 hh)
  exact (mem_filter.mp hi).2 hs

theorem disjoint19 : Disjoint X.zSites19 X.dSites19 :=
  disjoint_left.mpr fun _ hz => (mem_sdiff.mp (mem_filter.mp hz).1).2

theorem separate19 : Disjoint X.zGroup19 X.dGroup19 := by
  refine disjoint_left.mpr fun S hs hh => ?_
  obtain ⟨i,hz,rfl⟩ := mem_image.mp hs
  obtain ⟨j,hd,he⟩ := mem_image.mp hh
  obtain rfl := X.entry.injective he
  exact disjoint_left.mp X.disjoint19 hz hd

theorem cardZ19 : X.zGroup19.card = X.zSites19.card :=
  card_image_of_injective _ X.entry.injective

theorem cardD19 : X.dGroup19.card = X.dSites19.card :=
  card_image_of_injective _ X.entry.injective

theorem totalCard19 :
    X.total19.card = X.paidSitesAll.card + (X.zGroup19.card + X.dGroup19.card) := by
  rw [total19,card_union_of_disjoint X.outside19,card_union_of_disjoint X.separate19]

def zChoice19 (i : X.zGroup19) : C.Z19Site i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

def dChoice19 (i : X.dGroup19) : C.D19Site i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

theorem otherSites19 :
    X.outsiders X.total19 = X.outsiders X.paidSitesAll \ (X.zSites19 ∪ X.dSites19) := by
  ext i
  simp only [outsiders,total19,zGroup19,dGroup19,mem_sdiff,mem_filter,mem_union,
    mem_image,X.entry.injective.eq_iff,exists_eq_right]
  tauto

theorem gap_decrease19 :
    X.balanceGap X.total19 X.pagePrice ≤ X.balanceGap X.paidSitesAll X.pagePrice -
      (X.pageGap - X.gap19) := by
  have hs : X.zSites19 ∪ X.dSites19 ⊆ X.outsiders X.paidSitesAll :=
    (union_subset X.zSub19 (X.dSub19.trans X.page_pending_sub)).trans X.pending_smaller
  rw [balanceGap,balanceGap,X.otherSites19,sum_sdiff_eq_sub hs,pageGap,gap19,
    sum_sdiff_eq_sub X.dSub19,sub_sub_cancel]
  refine sub_le_sub_left ?_ _
  have he : (∑ i ∈ X.dSites19, (X.poolPrice X.paidSitesAll i - 86)) =
      ∑ i ∈ X.dSites19, (X.pagePrice i - 86) := by
    refine sum_congr rfl fun i hi => ?_
    rw [pagePrice,ite_eq_right (mem_filter.mp (X.dSub19 hi)).2]
  rw [he,sum_union X.disjoint19]
  refine le_add_of_nonneg_left (sum_nonneg fun i hi => sub_nonneg.mpr ?_)
  have ht := (mem_filter.mp (X.zSub19 hi)).2.2.2.le
  unfold pagePrice
  split
  · exact le_min le_rfl ht
  exact ht

include h hi in
theorem shortfall19 : X.balanceGap X.total19 X.pagePrice ≤ X.gap19 + X.extraCredit := by
  linarith only [X.gap_decrease19,X.page_shortfall h hi]

end RegularIndex

end
end Tuza.ColorPlan


import Tuza.Short19KClients

/-! # Adding the §19 clients to the selected sites without changing the other prices -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {Z D E : Finset (Edges V)} {i : Fin (singleCount F)} (L : C.KLabels X.shortMembers)
    (A : ∀ i : Z, X.ZK19Site i.val) (B : ∀ i : D, X.DK19Site i.val)

include h hi

include A B in
theorem combinedK19 [Nonempty V] (hd : Disjoint Z D)
    (he : Disjoint X.paidSitesAll (Z ∪ D)) :
    X.LocalPageTeam P K (X.paidSitesAll ∪ (Z ∪ D)) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (82 * Z.card + 151/2 * D.card - KRequest19.refund (X.dzOrders19 A B h)) + 86 * X.independentSites.card)
      19 (packingNumber G + 2 * (X.paidSitesAll ∪ (Z ∪ D)).card) := by
  obtain ⟨q,hq,hA⟩ := X.settle_DZK19 h hi P K A B L
  refine ⟨fun w => q w + 86 * X.independentSites.card,?_,fun w => ?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add hq le_rfl
  have H := X.union_team_local h P K (hA w) (X.independent_team_local h hi P K)
    (fun _ _ _ _ _ _ _ h => h)
  simp only [or_false] at H
  have hc := card_union_of_disjoint he
  rw [X.all_card,card_union_of_disjoint hd] at hc
  rw [hc,paidSitesAll,union_right_comm]
  refine H.relax le_rfl (by decide) ?_
  simp only [Nat.cast_add]
  linarith only [X.main_team_terms, Nat.cast_nonneg (α := ℝ) X.independentSites.card,
    Nat.cast_nonneg (α := ℝ) Z.card, Nat.cast_nonneg (α := ℝ) D.card]

section
omit h hi

def dSitesK19 := X.pagePending.filter fun i => Nonempty (X.DK19Site (X.entry i))
def zSitesK19 := (X.pending \ X.dSitesK19).filter fun i => Nonempty (X.ZK19Site (X.entry i))

def dGroupK19 := X.dSitesK19.image X.entry
def zGroupK19 := X.zSitesK19.image X.entry
def totalK19 := X.paidSitesAll ∪ (X.zGroupK19 ∪ X.dGroupK19)

def gapK19 := ∑ i ∈ X.pagePending \ X.dSitesK19, (X.poolPrice X.paidSitesAll i - 86)

theorem dSubK19 : X.dSitesK19 ⊆ X.pagePending := filter_subset _ _
theorem zSubK19 : X.zSitesK19 ⊆ X.pending := (filter_subset _ _).trans sdiff_subset

theorem groupSubK19 :
    X.zGroupK19 ∪ X.dGroupK19 ⊆ (X.outsiders X.paidSitesAll).image X.entry := by
  rw [zGroupK19,dGroupK19,← image_union]
  exact image_mono X.entry ((union_subset X.zSubK19 (X.dSubK19.trans X.page_pending_sub)).trans
    X.pending_smaller)

theorem subK19 : X.totalK19 ⊆ X.further.image X.entry :=
  union_subset X.all_sub (X.groupSubK19.trans (image_mono X.entry (filter_subset _ _)))

theorem outsideK19 : Disjoint X.paidSitesAll (X.zGroupK19 ∪ X.dGroupK19) := by
  refine disjoint_left.mpr fun S hs hh => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (X.groupSubK19 hh)
  exact (mem_filter.mp hi).2 hs

theorem disjointK19 : Disjoint X.zSitesK19 X.dSitesK19 :=
  disjoint_left.mpr fun _ hz => (mem_sdiff.mp (mem_filter.mp hz).1).2

theorem separateK19 : Disjoint X.zGroupK19 X.dGroupK19 := by
  refine disjoint_left.mpr fun S hs hh => ?_
  obtain ⟨i,hz,rfl⟩ := mem_image.mp hs
  obtain ⟨j,hd,he⟩ := mem_image.mp hh
  obtain rfl := X.entry.injective he
  exact disjoint_left.mp X.disjointK19 hz hd

theorem cardZK19 : X.zGroupK19.card = X.zSitesK19.card :=
  card_image_of_injective _ X.entry.injective

theorem cardDK19 : X.dGroupK19.card = X.dSitesK19.card :=
  card_image_of_injective _ X.entry.injective

theorem totalCardK19 :
    X.totalK19.card = X.paidSitesAll.card + (X.zGroupK19.card + X.dGroupK19.card) := by
  rw [totalK19,card_union_of_disjoint X.outsideK19,card_union_of_disjoint X.separateK19]

def zChoiceK19 (i : X.zGroupK19) : X.ZK19Site i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

def dChoiceK19 (i : X.dGroupK19) : X.DK19Site i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

theorem otherSitesK19 :
    X.outsiders X.totalK19 = X.outsiders X.paidSitesAll \ (X.zSitesK19 ∪ X.dSitesK19) := by
  ext i
  simp only [outsiders,totalK19,zGroupK19,dGroupK19,mem_sdiff,mem_filter,mem_union,
    mem_image,X.entry.injective.eq_iff,exists_eq_right]
  tauto

theorem gap_decreaseK19 :
    X.balanceGap X.totalK19 X.pagePrice ≤ X.balanceGap X.paidSitesAll X.pagePrice -
      (X.pageGap - X.gapK19) := by
  have hs : X.zSitesK19 ∪ X.dSitesK19 ⊆ X.outsiders X.paidSitesAll :=
    (union_subset X.zSubK19 (X.dSubK19.trans X.page_pending_sub)).trans X.pending_smaller
  rw [balanceGap,balanceGap,X.otherSitesK19,sum_sdiff_eq_sub hs,pageGap,gapK19,
    sum_sdiff_eq_sub X.dSubK19,sub_sub_cancel]
  refine sub_le_sub_left ?_ _
  have he : (∑ i ∈ X.dSitesK19, (X.poolPrice X.paidSitesAll i - 86)) =
      ∑ i ∈ X.dSitesK19, (X.pagePrice i - 86) := by
    refine sum_congr rfl fun i hi => ?_
    rw [pagePrice,ite_eq_right (mem_filter.mp (X.dSubK19 hi)).2]
  rw [he,sum_union X.disjointK19]
  refine le_add_of_nonneg_left (sum_nonneg fun i hi => sub_nonneg.mpr ?_)
  have ht := (mem_filter.mp (X.zSubK19 hi)).2.2.2.le
  unfold pagePrice
  split
  · exact le_min le_rfl ht
  exact ht

include h hi in
theorem shortfallK19 : X.balanceGap X.totalK19 X.pagePrice ≤ X.gapK19 + X.extraCredit := by
  linarith only [X.gap_decreaseK19,X.page_shortfall h hi]

theorem dExtension19 : X.dSites19 ⊆ X.dSitesK19 := by
  intro i hi
  obtain ⟨hi,⟨D⟩⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,⟨⟨D.long,D.short,D.last,D.red,D.opposite,D.face,D.basic,D.empty,D.small,
    D.marked,⟨D.dest.val,mem_union_left _ D.dest.property⟩,D.partner⟩⟩⟩

theorem gap_improves19 : X.gapK19 ≤ X.gap19 := by
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun hd => (mem_sdiff.mp hi).2 (X.dExtension19 hd)⟩
  exact fun _ hi _ => sub_nonneg.mpr
    (mem_filter.mp (X.page_pending_sub (mem_sdiff.mp hi).1)).2.2.2.le

end
end RegularIndex

end
end Tuza.ColorPlan


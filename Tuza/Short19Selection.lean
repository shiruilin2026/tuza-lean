import Tuza.Short19Batch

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
    (A : ∀ i : Z, C.Z19Site i.val) (B : ∀ i : D, C.D19Site i.val)

include h hi

/-- A new neighbor is paid in full. Any delegated contact still comes
from the original group, so the old purchase and orders continue to work. -/
theorem other19 (ho : i ∈ X.outsiders (X.paidSitesAll ∪ E)) :
    X.LocalPageBill P (X.paidSitesAll ∪ E) (X.selectedRule L) i (X.pagePrice i) 21 1 := by
  have ho' : i ∈ X.outsiders X.paidSitesAll :=
    mem_filter.mpr ⟨(mem_filter.mp ho).1,fun ht => (mem_filter.mp ho).2 (mem_union_left _ ht)⟩
  obtain ⟨q,hq,ha⟩ := X.selected_prices_local h hi P L ho'
  refine ⟨q,hq,fun w => ?_⟩
  obtain ⟨Q,B,u,hp,ht,hl⟩ := ha w
  refine ⟨Q,B,u,hp,?_,hl⟩
  intro K b σ c s T e k I hd hn hg
  obtain ⟨hf,hm⟩ := ht K b σ c s T e k I hd hn hg
  refine ⟨hf,fun hnr => ?_⟩
  obtain ⟨hx,hy⟩ := hm hnr
  refine ⟨hx,?_⟩
  split
  · refine or_iff_not_imp_left.mpr fun hb hr => ?_
    have hr' : X.Delegates X.paidSitesAll (X.selectedRule L w) i T := by
      obtain ⟨U,_,f,e,r,J,he,hU⟩ := hr
      exact ⟨U,mem_union_left _ hU.1,f,e,r,J,he,hU⟩
    rw [ite_eq_left (X.delegate_near h _ _ hr')] at hy
    exact hy.resolve_left hb hr'
  rename_i hn'
  have hm' : ¬ X.Near X.paidSitesAll i T := by
    rintro ⟨j,hj,hU,hT⟩
    exact hn' ⟨j,hj,mem_union_left _ hU,hT⟩
  rwa [ite_eq_right hm'] at hy

include A B in
theorem combined19 [Nonempty V] (hd : Disjoint Z D)
    (he : Disjoint X.paidSitesAll (Z ∪ D)) :
    X.LocalPageTeam P K (X.paidSitesAll ∪ (Z ∪ D)) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (82 * Z.card + 151/2 * D.card) + 86 * X.independentSites.card)
      19 (packingNumber G + 2 * (X.paidSitesAll ∪ (Z ∪ D)).card) := by
  obtain ⟨q,hq,hA⟩ := X.settle_DZ19 h hi P K A B L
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

end RegularIndex

end
end Tuza.ColorPlan


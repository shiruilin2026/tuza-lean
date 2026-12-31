import Tuza.FlexBound

/-! # Separating the regular sites from the reserve for priority comparisons -/
namespace Tuza.ColorPlan.RegularIndex
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem regular_reserve_sub : X.sites ⊆ X.reserveSites := by
  intro i hi'
  refine mem_sdiff.mpr ⟨mem_univ _,fun ht => ?_⟩
  exact (mem_sdiff.mp (X.further_outside (mem_filter.mp
    (X.supply_out (X.retained_sub ht))).1)).2 hi'

/-- Both the scarce singles and the givers are weak. A regular site has
an unused strong edge, so it cannot occur in either class. -/
theorem scarce_reserve_regular_sub :
    C.scarceSites ⊆ (X.reserveSites \ (X.givers ∪ X.sites)).image X.entry := by
  intro S hs
  obtain ⟨i,hf,rfl⟩ := mem_image.mp (X.scarce_sub hs)
  refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
  · refine mem_sdiff.mpr ⟨mem_univ _,fun ht => ?_⟩
    exact X.outside_scarce _ (X.supply_out (X.retained_sub ht)) hs
  intro hu
  rcases mem_union.mp hu with hg|hr
  · exact (mem_filter.mp hg).2.1 hs
  exact (mem_sdiff.mp (X.further_outside hf)).2 hr

include h hi

theorem regular_givers_disjoint : Disjoint X.sites X.givers := by
  refine disjoint_left.mpr fun i hi' hg => ?_
  have R := X.site ⟨i,hi'⟩
  exact (X.giver_weak h hi hg).2.1 _ R.mem R.unused

theorem reserve_scarce_regular_count :
    C.scarceSites.card + X.givers.card + X.sites.card ≤ X.reserveSites.card := by
  have hs := (card_le_card X.scarce_reserve_regular_sub).trans card_image_le
  have hu := card_sdiff_add_card_eq_card (union_subset X.givers_sub X.regular_reserve_sub)
  rw [card_union_of_disjoint (X.regular_givers_disjoint h hi).symm] at hu
  omega

theorem matched_scarce_count : X.matchedSites.card ≤ C.scarceSites.card := by
  have hs (i : X.matchedSites) :
      ∃ S ∈ C.scarceSites, C.ReserveMate (X.entry i) S := by
    obtain ⟨_,H⟩ := (mem_filter.mp i.property).2
    exact ⟨_,H.1,H⟩
  choose S hS hmate using hs
  have hinj : Function.Injective (fun i : X.matchedSites => (⟨S i,hS i⟩ : C.scarceSites)) := by
    intro i j he
    have hh : S i = S j := congrArg Subtype.val he
    exact Subtype.ext (X.entry.injective ((hmate i).unique h hi (X.entry_single _)
      (X.entry_single _) (hh.symm ▸ hmate j)))
  simpa using Fintype.card_le_of_injective _ hinj

/-- The scarce targets needed by the matching do not consume any
regular site or giver. -/
theorem reserve_regular_count :
    X.matchedSites.card + X.givers.card + X.sites.card ≤ X.reserveSites.card := by
  have := X.reserve_scarce_regular_count h hi
  have := X.matched_scarce_count h hi
  omega

theorem reserve_regular_available :
    X.matchedSites.card + X.sites.card ≤ (X.reserveSites \ X.givers).card := by
  have := card_sdiff_add_card_eq_card X.givers_sub
  have := X.reserve_regular_count h hi
  omega

end
end Tuza.ColorPlan.RegularIndex

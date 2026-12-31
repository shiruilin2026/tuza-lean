import Tuza.StripSquare

/-! # Triangle-minimal obstructions to the manuscript's main coefficient -/
namespace Tuza
open Finset Components FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


/-- Minimality refers to the triangle family, so irrelevant edges can be ignored. -/
structure Critical49 (G : SimpleGraph V) : Prop where
  bad : 49 * packingNumber G < 20 * coveringNumber G
  minimal : ∀ H : SimpleGraph V, triangles H ⊂ triangles G → Bound49 H

theorem critical49_exists {G : SimpleGraph V} (h : ¬Bound49 G) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧ Critical49 H := by
  by_cases hx : ∀ H : SimpleGraph V, triangles H ⊂ triangles G → Bound49 H
  · exact ⟨G,Subset.rfl,lt_of_not_ge h,hx⟩
  push Not at hx
  obtain ⟨K,hk,hK⟩ := hx
  obtain ⟨H,hH,hc⟩ := critical49_exists hK
  exact ⟨H,hH.trans hk.1,hc⟩
termination_by (triangles G).card
decreasing_by exact card_lt_card hk

namespace Critical49
variable (h : Critical49 G)
include h

theorem smaller (H : SimpleGraph V) (hs : triangles H ⊆ triangles G)
    (hp : packingNumber H < packingNumber G) :
    20 * coveringNumber H ≤ 49 * packingNumber H := by
  refine h.minimal H ⟨hs,fun hg => ?_⟩
  rw [packingNumber,packingNumber,Subset.antisymm hs hg] at hp
  exact lt_irrefl _ hp


theorem single_component : parts (triangles G) = {triangles G} := by
  have d := decomposition (triangles G)
  have hj : triangles G ∈ parts (triangles G) := by
    by_contra hn
    apply h.bad.not_ge
    rw [coveringNumber,packingNumber,d.tau_sum (triangles_triple G),
      d.nu_sum (triangles_triple G),mul_sum,mul_sum]
    refine sum_le_sum fun J hJ => ?_
    have hs : triangles (graphOf J) ⊂ triangles G := by
      rw [component_triangles hJ]
      exact ⟨d.subset hJ,fun hg => hn ((Subset.antisymm (d.subset hJ) hg) ▸ hJ)⟩
    simpa only [Bound49,coveringNumber,packingNumber,component_triangles hJ]
      using h.minimal _ hs
  ext J
  rw [mem_singleton]
  refine ⟨fun hJ => ?_,by rintro rfl; exact hj⟩
  by_contra hne
  obtain ⟨T,ht⟩ := d.nonempty J hJ
  obtain ⟨e,he⟩ := (triangles_triple G).ne (d.subset hJ ht)
  exact disjoint_left.mp (d.disjoint hJ hj hne) (subset_support ht he)
    (subset_support (d.subset hJ ht) he)

theorem large : 11 ≤ packingNumber G ∧
    56937 * deficit (triangles G) < 2057 * packingNumber G ∧
    49 * packingNumber G < 20 * rounded170127 (triangles G) := by
  have hj : triangles G ∈ parts (triangles G) := by rw [h.single_component]; simp
  have ht : 49 * nu (triangles G) < 20 * rounded170127 (triangles G) :=
    h.bad.trans_le (Nat.mul_le_mul_left _ (tau_le_rounded170127 hj))
  exact ⟨Nat.lt_of_not_ge (fun hn => ht.not_ge (rounded170127_small hn)),
    lt_of_not_ge (fun hd => ht.not_ge (rounded170127_deficit hd)),ht⟩

theorem anchored : ∃ f d, AnchoredBook G f d := by
  by_contra! hn
  have := without_anchored_book hn
  have := h.bad
  omega

theorem square : ThickSquare G := by
  by_contra hn
  exact h.bad.not_ge (without_thick_square hn)

/-- Every edge in a triangle occurs in some minimum cover. -/
theorem cover_through {T : Edges V} {e : Sym2 V} (ht : T ∈ triangles G) (he : e ∈ T) :
    ∃ D, IsCover (triangles G) D ∧ D.card = coveringNumber G ∧ e ∈ D ∧
      20 * (D.card - 1) ≤ 49 * packingNumber G := by
  let H := graphOf ((triangles G).filter fun U => e ∉ U ∧ e ∉ U)
  have hh : triangles H = (triangles G).filter fun U => e ∉ U ∧ e ∉ U :=
    strip_pair_triangles G e e
  have hs : triangles H ⊂ triangles G := by
    rw [hh]
    exact ⟨filter_subset _ _,fun hh' => (mem_filter.mp (hh' ht)).2.1 he⟩
  have hmin : 20 * coveringNumber H ≤ 49 * packingNumber H := h.minimal _ hs
  have hp : packingNumber H ≤ packingNumber G := by
    obtain ⟨P,hP,heq⟩ := exists_packing (triangles H)
    have hp' : IsPacking (triangles G) P := ⟨hP.1.trans hs.1,hP.2⟩
    exact heq.ge.trans hp'.card_le
  obtain ⟨D,hD,hc⟩ := (triangles_triple H).exists_cover
  change D.card = coveringNumber H at hc
  have hcov : IsCover (triangles G) (insert e D) := by
    intro U hu
    by_cases he' : e ∈ U
    · exact ⟨e,he',mem_insert_self _ _⟩
    obtain ⟨a,ha,ha'⟩ := hD U (hh ▸ mem_filter.mpr ⟨hu,he',he'⟩)
    exact ⟨a,ha,mem_insert_of_mem ha'⟩
  have hb := h.bad
  have hl : coveringNumber G ≤ (insert e D).card := hcov.tau_le
  have hu := card_insert_le e D
  exact ⟨_,hcov,by omega,mem_insert_self _ _,by omega⟩

theorem exact_cover : coveringNumber G = 49 * packingNumber G / 20 + 1 := by
  have hj : triangles G ∈ parts (triangles G) := by rw [h.single_component]; simp
  obtain ⟨T,ht⟩ := (decomposition (triangles G)).nonempty _ hj
  obtain ⟨e,he⟩ := (triangles_triple G).ne ht
  obtain ⟨_,_,hc,_,hh⟩ := h.cover_through ht he
  have := h.bad
  omega

end Critical49
end
end Tuza

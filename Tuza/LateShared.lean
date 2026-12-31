import Tuza.LateDifferent

/-! # The common old tip when the third demand has an option (§21)

Here we bound the actual full and exterior lists. Four exterior
options force exactly the doubled configuration used for the tail
substitutions. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


theorem option_subset (C : ColorPlan G F) (e : Sym2 V) :
    C.exteriorOptions e ⊆ C.baseKeys e :=
  fun _ ha => C.mem_baseKeys.mpr (mem_exteriorOptions.mp ha).2

theorem option_two (hk : 2 ≤ (C.exteriorOptions e).card) :
    Two (C.ExteriorOption e) := by
  obtain ⟨_, _, ha, hb, hn⟩ := one_lt_card_iff.mp hk
  exact ⟨_, _, mem_exteriorOptions.mp ha, mem_exteriorOptions.mp hb, hn⟩

include h hinj in
theorem other_options (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (hk : 2 ≤ (C.exteriorOptions f).card) :
    C.baseKeys e ⊆ C.exteriorOptions f ∧ C.baseKeys e = C.exteriorOptions e := by
  obtain ⟨_, _, A, B, hn⟩ := option_two hk
  have hu : C.baseKeys e ⊆ C.exteriorOptions f := by
    intro a ha
    apply mem_exteriorOptions.mpr
    rcases C.base_pair_limit h hinj hs he hf hef (C.mem_baseKeys.mp ha) A.2 B.2 hn with he|he
    · exact he.symm ▸ A
    exact he.symm ▸ B
  refine ⟨hu, Subset.antisymm ?_ (option_subset _ _)⟩
  intro a ha
  exact mem_exteriorOptions.mpr ⟨(mem_exteriorOptions.mp (hu ha)).1, C.mem_baseKeys.mp ha⟩

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r)
include D h

theorem gap_excludes : ¬ C.AnyKey g r := fun P =>
  C.exterior_pair h D.single D.left D.right D.third D.ef D.eg D.fg
    D.first.basic.any D.second.basic.any P D.first.basic.1

theorem old_ne (H : C.BaseKey g k) : k ≠ r := fun he =>
  D.gap_excludes h (.inr (he ▸ H))

theorem gap_has_base (A : C.ExteriorOption e a) :
    C.fullTriangles g ⊆ C.baseTriangles g := by
  have hp (k) (hk : C.PlainKey g k) : k ∉ extended G F := by
    by_cases ha : k = a
    · exact ha.symm ▸ A.1
    have hr : k ≠ r := fun he => D.gap_excludes h (he ▸ hk.any)
    exact False.elim (C.no_list_triple h D.single D.third D.right D.left D.fg.symm
      D.eg.symm D.ef.symm hk D.second.basic.plain (.inr A.2) hr ha (D.different h A.2))
  have hu := only_exterior_plain hp
  rwa [D.gap, empty_union] at hu

theorem basic_common (H : C.ExteriorOption g k) (ht : T ∈ C.basicTriangles e) :
    SinglePartner F S T := D.swap.partner_second h H (D.old_ne h H.2) ht

include hinj
theorem fixed_second (H : C.ExteriorOption g k) (A : C.BaseKey e a) :
    C.fullTriangles f = C.basicTriangles f := by
  have hu := D.swap.third_option h H (D.old_ne h H.2)
  rw [D.no_other_base h hinj H A, union_empty] at hu
  exact Subset.antisymm hu (C.basic_sub_full _)

theorem limits (H : C.ExteriorOption g k) (A : C.BaseKey e a) :
    (C.baseKeys e).card ≤ 2 ∧ (C.baseKeys g).card ≤ 2 ∧
    (C.exteriorOptions e).card ≤ 2 ∧ (C.exteriorOptions g).card ≤ 2 := by
  have he := at_most_two h hinj D.single D.left D.third D.eg H.2
  have hg := at_most_two h hinj D.single D.third D.left D.eg.symm A
  rw [← C.card_baseKeys h D.single D.left] at he
  rw [← C.card_baseKeys h D.single D.third] at hg
  exact ⟨he, hg, (card_le_card (option_subset _ _)).trans he,
    (card_le_card (option_subset _ _)).trans hg⟩

theorem extra_length (H : C.ExteriorOption g k) (A : C.BaseKey e a)
    (hc : 2 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card) :
    (C.fullTriangles g).card ≤ 2 ∧ (C.fullTriangles e).card ≤ 3 ∧
      (C.fullTriangles f).card = 1 := by
  have hn : (C.exteriorOptions e).Nonempty := by
    by_cases he : (C.exteriorOptions e).card = 0
    · rw [he, zero_add] at hc
      have hne := (other_options h hinj D.single D.left D.third D.eg hc).2
      exact ⟨_, hne ▸ (C.mem_baseKeys.mpr A)⟩
    exact card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨b, hb⟩ := hn
  have he := (card_le_card (D.third_option h H (D.old_ne h H.2))).trans (card_union_le _ _)
  rw [D.count_first, ← C.card_baseKeys h D.single D.left] at he
  have hg := card_le_card (D.gap_has_base h (mem_exteriorOptions.mp hb))
  rw [← C.card_baseKeys h D.single D.third] at hg
  obtain ⟨hl, hr, _⟩ := D.limits h hinj H A
  rw [D.fixed_second h hinj H A, D.swap.count_first]
  omega

theorem all_outer (H : C.ExteriorOption g k) (A : C.BaseKey e a)
    (hc : 3 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card) :
    C.baseKeys e = C.exteriorOptions e ∧ C.baseKeys g = C.exteriorOptions g := by
  obtain ⟨he, hg, _, _⟩ := D.limits h hinj H A
  constructor
  · by_cases hm : 2 ≤ (C.exteriorOptions g).card
    · exact (other_options h hinj D.single D.left D.third D.eg hm).2
    exact (eq_of_subset_of_card_le (option_subset _ _) (by omega)).symm
  by_cases hm : 2 ≤ (C.exteriorOptions e).card
  · exact (other_options h hinj D.single D.third D.left D.eg.symm hm).2
  exact (eq_of_subset_of_card_le (option_subset _ _) (by omega)).symm

theorem triple_length (H : C.ExteriorOption g k) (A : C.BaseKey e a)
    (hc : (C.exteriorOptions e).card + (C.exteriorOptions g).card = 3) :
    (C.fullTriangles g).card + (C.fullTriangles e).card ≤ 4 ∧
    (C.fullTriangles g).card ≤ 2 ∧ (C.fullTriangles e).card ≤ 3 ∧
    (C.fullTriangles f).card = 1 := by
  obtain ⟨hl, hr⟩ := D.all_outer h hinj H A hc.ge
  have hm := C.mem_baseKeys.mpr A
  rw [hl] at hm
  have he := (card_le_card (D.third_option h H (D.old_ne h H.2))).trans (card_union_le _ _)
  rw [D.count_first, ← C.card_baseKeys h D.single D.left, hl] at he
  have hg := card_le_card (D.gap_has_base h (mem_exteriorOptions.mp hm))
  rw [← C.card_baseKeys h D.single D.third, hr] at hg
  exact ⟨by omega, D.extra_length h hinj H A (by omega)⟩

theorem four_options (H : C.ExteriorOption g k) (A : C.BaseKey e a)
    (hc : 4 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card) :
    Two (fun t => C.ExteriorOption e t ∧ C.ExteriorOption g t) := by
  obtain ⟨_, _, he, hg⟩ := D.limits h hinj H A
  have hl : 2 ≤ (C.exteriorOptions g).card := by omega
  obtain ⟨a, b, ha, hb, hn⟩ := option_two hl
  have hs := (other_options h hinj D.single D.third D.left D.eg.symm (by omega)).1
  exact ⟨a, b, ⟨mem_exteriorOptions.mp (hs (C.mem_baseKeys.mpr ha.2)), ha⟩,
    ⟨mem_exteriorOptions.mp (hs (C.mem_baseKeys.mpr hb.2)), hb⟩, hn⟩

end ShortDuo
end Tuza.ColorPlan

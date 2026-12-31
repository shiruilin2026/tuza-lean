import Tuza.LateDuo
import Tuza.ThirdDispensable
import Tuza.MultipleTail

/-! # Additions on the initially empty third demand (§21)

Each released base occurs at most once at a single. Three demands
using bases consequently use one common class. In particular they
cannot include an exterior option. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


include h hinj in
theorem base_fork (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (A : C.BaseKey e a) (B : C.BaseKey f b) (H : C.BaseKey g k) : a = b ∨ a = k := by
  by_contra! hn
  obtain ⟨_, _, _, ca, ta, ra, ha⟩ := A
  obtain ⟨_, _, _, cb, tb, rb, hb⟩ := B
  obtain ⟨_, _, _, ck, tk, rk, hk⟩ := H
  have P := C.two_base_contacts h hinj hs he hf hef ha hb rfl rfl ca cb ra rb ta tb hn.1
  have Q := C.two_base_contacts h hinj hs he hg heg ha hk rfl rfl ca ck ra rk ta tk hn.2
  obtain rfl := P.unique h.feasible Q
  obtain rfl := cb.same_input ck h.feasible hinj
  exact hfg (common_partner_unique h hs hf hg hb hk tb tk).1

include h hinj in
theorem three_base_keys (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (A : C.BaseKey e a) (B : C.BaseKey f b) (H : C.BaseKey g k) :
    a = b ∧ a = k ∧ k ∈ extended G F := by
  have h₁ := base_fork h hinj hs he hf hg hef heg hfg A B H
  have h₂ := base_fork h hinj hs hf he hg hef.symm hfg heg B A H
  have h₃ := base_fork h hinj hs hg he hf heg.symm hfg.symm hef H A B
  obtain rfl : a = b := by grind only
  obtain rfl : a = k := by grind only
  exact ⟨rfl, rfl, by_contra fun hn => C.exterior_pair h hs he hf hg hef heg hfg
    (.inr A) (.inr B) (.inr H) hn⟩

theorem only_exterior_plain (H : ∀ k, C.PlainKey e k → k ∉ extended G F) :
    C.fullTriangles e ⊆ C.basicTriangles e ∪ C.baseTriangles e := by
  intro T ht
  obtain ⟨ht, p, hp, q, hq, rfl⟩ := C.mem_fullTriangles.mp ht
  by_cases hm : p ∈ bases (F \ C.B)
  · obtain ⟨i, hi, he⟩ := mem_biUnion.mp hm
    have hb := C.released_base hi hp he
    obtain ⟨d, hd, _⟩ := C.input _ hb
    exact mem_union_right _ (C.mem_baseTriangles.mpr
      ⟨ht, _, _, _, ⟨_, hb, he, hd⟩, hq, rfl⟩)
  have hn := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, hm⟩
  obtain ⟨k, hk⟩ := C.tag_of_red hq
  have ho := H _ ⟨_, hn, _, hk, hq, ht⟩
  obtain rfl := C.exterior_tag hk ho
  exact mem_union_left _ (C.mem_basicTriangles.mpr ⟨ht, _, hn, _, ho, rfl⟩)

include h in
theorem others_limit (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (H : C.BaseKey f k) (hn : ¬ C.BaseKey e k) (hi : C.DistinctInputs) :
    (C.baseTriangles e).card ≤ 1 := by
  rw [← C.card_baseKeys h hs he]
  refine card_le_one.mpr ?_
  intro a ha b hb
  by_contra hne
  rw [mem_baseKeys] at ha hb
  rcases C.base_pair_limit h hi hs hf he hef.symm H ha hb hne with rfl|rfl
  · exact hn ha
  exact hn hb

include h hinj in
theorem at_most_two (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (H : C.BaseKey f k) : (C.baseTriangles e).card ≤ 2 := by
  by_contra! hn
  exact C.three_base_exclusion h hinj hs he hf hef
    ((C.three_base_iff h hs he).mpr hn) ⟨_, H⟩

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include D

theorem no_third (A : C.BasicKey g k) : False := by
  obtain ⟨ho, p, hp, ht⟩ := A
  have ha := C.mem_basicTriangles.mpr ⟨ht, p, hp, k, ho, rfl⟩
  rw [D.gap] at ha
  exact notMem_empty _ ha

theorem count_first : (C.basicTriangles e).card = 1 := by
  rw [← C.card_basicKeys D.single D.left, D.first, card_singleton]

include h

theorem third_key (hne : r ≠ s) (K : C.AnyKey g k) : k = r ∨ k = s := by
  by_contra! hn
  exact C.no_list_triple h D.single D.left D.right D.third D.ef D.eg D.fg
    D.first.basic.plain D.second.basic.plain K hne hn.1.symm hn.2.symm

theorem third_lists (hne : r ≠ s) :
    C.fullTriangles g ⊆ C.baseTriangles g ∧
    C.baseKeys g ⊆ {r, s} ∧ (C.fullTriangles g).card ≤ 2 := by
  have ho (k) (hk : C.PlainKey g k) : k ∉ extended G F :=
    (D.third_key h hne hk.any).elim (fun he => he.symm ▸ D.first.basic.1)
      (fun he => he.symm ▸ D.second.basic.1)
  have hs := only_exterior_plain ho
  rw [D.gap, empty_union] at hs
  have hb : C.baseKeys g ⊆ {r, s} := by
    intro k hk
    rw [mem_insert, mem_singleton]
    exact D.third_key h hne (.inr (C.mem_baseKeys.mp hk))
  refine ⟨hs, hb, (card_le_card hs).trans ?_⟩
  rw [← C.card_baseKeys h D.single D.third]
  exact (card_le_card hb).trans card_le_two

theorem third_option (H : C.ExteriorOption g k) (hne : k ≠ s) :
    C.fullTriangles e ⊆ C.basicTriangles e ∪ C.baseTriangles e := by
  apply only_exterior_plain
  intro a ha
  by_cases hr : a = s
  · exact hr.symm ▸ D.second.basic.1
  by_cases hk : a = k
  · exact hk.symm ▸ H.1
  exact False.elim (C.no_list_triple h D.single D.left D.right D.third D.ef D.eg D.fg
    ha D.second.basic.plain (.inr H.2) hr hk hne.symm)

theorem partner_second (H : C.ExteriorOption g k) (hne : k ≠ s)
    (ht : T ∈ C.basicTriangles f) : SinglePartner F S T := by
  obtain ⟨p, hp, rfl⟩ := D.second.only ht
  obtain ⟨P, hP, hn, hm⟩ := C.base_loose_single h D.single D.third D.right D.fg.symm H.2 hp
    (a := s) (.inl ⟨D.second.basic.1, rfl⟩) (C.mem_basicTriangles.mp ht).1 hne.symm
  exact ⟨P, hP, hn, not_disjoint_iff.mpr ⟨p, by simp, hm⟩⟩

include hinj
theorem no_other_base (H : C.ExteriorOption g k) (A : C.BaseKey e a) :
    C.baseTriangles f = ∅ := by
  by_contra hn
  obtain ⟨_, B⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr hn)
  exact H.1 (three_base_keys h hinj D.single D.left D.right D.third D.ef D.eg D.fg A B H.2).2.2

theorem changed (H : C.ExteriorOption g k) (hne : k ≠ s)
    (ht : T ∈ C.fullTriangles e \ C.basicTriangles e) :
    T ∈ C.baseTriangles e ∧ C.baseTriangles f = ∅ ∧
      (C.fullTriangles e).card ≤ 3 := by
  obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
  have hb := (mem_union.mp (D.third_option h H hne ht)).resolve_left hn
  obtain ⟨_, A⟩ := base_triangles_nonempty ⟨_, hb⟩
  have hl := at_most_two h hinj D.single D.left D.third D.eg H.2
  refine ⟨hb, D.no_other_base h hinj H A, ?_⟩
  have hc := (card_le_card (D.third_option h H hne)).trans (card_union_le _ _)
  rw [D.count_first] at hc
  omega

end ShortDuo
end Tuza.ColorPlan

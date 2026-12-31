import Tuza.LateGrowth

/-! # When the two original basic contacts have different tips (§21)

The third list is confined to the two old colors. The proof also
constructs the transversal certifying each discardable incidence. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include h D

theorem certify_right {W U : Finset (Sym2 V)}
    (ht : C.Incidence S T f p) (hw : C.Incidence S W e q)
    (hu : C.Incidence S U g k) (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k)
    (hs : SinglePartner F S T) : C.Dispensable S T := by
  let κ (i : S) := if i.val = f then p else if i.val = e then q else k
  let P (i : S) := if i.val = f then T else if i.val = e then W else U
  have hc (i : S) : (i.val = f ∧ κ i = p ∧ P i = T) ∨ (i.val = e ∧ κ i = q ∧ P i = W) ∨
      (i.val = g ∧ κ i = k ∧ P i = U) := by
    have hS := triangles_triple G S ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
    have he : ({f, e, g} : Finset _) = S := eq_of_subset_of_card_le
      (insert_subset D.right (insert_subset D.left (singleton_subset_iff.mpr D.third)))
      (by simp [card_insert_of_notMem, D.ef.symm, D.fg, D.eg, hS])
    have hb : i.val ∈ ({f, e, g} : Finset _) := he.symm ▸ i.property
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with hb|hb|hb <;> simp [κ, P, hb, D.ef, D.fg.symm, D.eg.symm]
  refine ⟨hs, P, κ, ⟨?_, ?_⟩, ⟨f, D.right⟩, by simp [P]⟩
  · intro i j hij
    apply Subtype.ext
    have hi := hc i
    have hj := hc j
    grind only
  intro i
  rcases hc i with ⟨hi, hk, hh⟩|⟨hi, hk, hh⟩|⟨hi, hk, hh⟩ <;> rw [hi, hk, hh] <;> assumption

theorem misses (H : C.BaseKey g r) : ¬ C.AnyKey f r :=
  fun A => C.exterior_pair h D.single D.left D.right D.third D.ef D.eg D.fg
    D.first.basic.any A (.inr H) D.first.basic.1

include hinj

theorem different_growth (hn : r ≠ s) (H : C.BaseKey g r) :
    C.fullTriangles e ⊆ C.basicTriangles e ∪ C.baseTriangles e ∧
    (C.baseTriangles e).card ≤ 1 ∧ (C.fullTriangles e).card ≤ 2 := by
  have hl := D.third_option h ⟨D.first.basic.1, H⟩ hn
  have hc := others_limit h D.single D.left D.third D.eg H
    (C.basic_not_base h D.single D.left D.first.basic) hinj
  have hj := (card_le_card hl).trans (card_union_le _ _)
  rw [D.count_first] at hj
  exact ⟨hl, hc, by omega⟩

theorem both_third (hn : r ≠ s) (H : C.BaseKey g r) (K : C.BaseKey g s) :
    C.fullTriangles e = C.basicTriangles e ∧
      ∀ T ∈ C.basicTriangles e, SinglePartner F S T := by
  refine ⟨Subset.antisymm ?_ (C.basic_sub_full _),
    fun _ ht => D.swap.partner_second h ⟨D.second.basic.1, K⟩ hn.symm ht⟩
  intro T ht
  rcases mem_union.mp ((D.different_growth h hinj hn H).1 ht) with ha|ha
  · exact ha
  obtain ⟨_, A⟩ := base_triangles_nonempty ⟨_, ha⟩
  rcases C.base_pair_limit h hinj D.single D.left D.third D.eg A H K hn with he|he
  · exact False.elim ((D.different h A) he.symm)
  exact False.elim ((D.swap.misses h K) (.inr (he ▸ A)))

theorem unique_third (H : C.BaseKey g r) (Q : C.BaseKey e k) :
    C.baseKeys g = {r} ∧ (C.fullTriangles g).card ≤ 1 := by
  have hn : r ≠ s := fun he => D.misses h H (he.symm ▸ D.second.basic.any)
  have he : C.baseKeys g = {r} := by
    ext a
    rw [mem_baseKeys, mem_singleton]
    refine ⟨fun P => ?_, fun he => he.symm ▸ H⟩
    rcases D.third_key h hn (.inr P) with hr|hs
    · exact hr
    subst a
    rcases C.base_pair_limit h hinj D.single D.left D.third D.eg Q H P hn with hq|hq
    · exact False.elim (D.different h Q hq.symm)
    exact False.elim (D.swap.misses h P (.inr (hq ▸ Q)))
  refine ⟨he, (card_le_card (D.third_lists h hn).1).trans ?_⟩
  rw [← C.card_baseKeys h D.single D.third, he, card_singleton]

theorem remaining_contact (H : C.BaseKey g r) (Q : C.BaseKey e k)
    (ht : T ∈ C.fullTriangles f) :
    ∃ U p t q, C.CommonContact S U f p t ∧ T = {f, p, t} ∧ C.Tag t q ∧
      q ≠ r ∧ (q = k ∨ C.Dispensable S T ∧ ¬ C.Dispensable U T) := by
  obtain ⟨ht, p, hp, t, hr, rfl⟩ := C.mem_fullTriangles.mp ht
  obtain ⟨q, hq⟩ := C.tag_of_red hr
  have hnb : p ∉ bases (F \ C.B) := by
    intro hb
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hb
    have hl := C.released_base hi hp hpi
    obtain ⟨l, hli, _⟩ := C.input _ hl
    have hm := C.mem_baseTriangles.mpr ⟨ht, p, l, t, ⟨i, hl, hpi, hli⟩, hr, rfl⟩
    rw [D.no_other_base h hinj ⟨D.first.basic.1, H⟩ Q] at hm
    exact notMem_empty _ hm
  have hp' := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, hnb⟩
  have hne : q ≠ r := by
    rintro rfl
    exact D.misses h H (.inl ⟨p, hp', t, hq, ht⟩)
  obtain ⟨U, hU, hn, hpu⟩ := C.base_loose_single h D.single D.third D.right D.fg.symm H hp'
    hq ht hne
  have W : C.CommonContact S U f p t := ⟨D.single, hU, hn.symm, D.right, hpu, hr, ht⟩
  refine ⟨_, _, _, _, W, rfl, hq, hne, ?_⟩
  by_cases he : q = k
  · exact .inl he
  have hk := D.different h Q
  obtain ⟨a, d, b, hc, hb, ha, ha'⟩ := Q
  obtain ⟨m, l, n, hm, hz, hn', ht'⟩ := H
  have A : C.SideBase S f e a d b := ⟨D.left, D.ef, ha', hc, ha⟩
  have B : C.SideBase S f g m l n := ⟨D.third, D.fg.symm, ht', hm, hn'⟩
  have hd := D.certify_right h (W.at_first h.feasible hq)
    (A.at_single h.feasible D.single hb) (B.at_single h.feasible D.single hz) he hne hk.symm
    ⟨_, hU, hn, not_disjoint_iff.mpr ⟨_, by simp, hpu⟩⟩
  exact .inr ⟨hd, fun hu => hn (assign h hinj hU D.single hu hd)⟩

end ShortDuo
end Tuza.ColorPlan

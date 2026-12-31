import Tuza.LateBalance

/-! # Remaining short lists (§§19 and 21)

The three singleton case starts with TripleOne.of_counts. For the
two singleton case ShortDuo.of_counts supplies the old colors.
Use ShortDuo.empty_quote when the third demand stays empty. Otherwise
the equal-color cases use shared_cases and only_marks_cases. The
different-color cases below return the two possible orientations,
then separate the two-ticket, change, request and spoke payments.

The local debits for tickets and splits are quoted to the common
purchasing system. Their assignment across sites is separate from
this reduction.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
include D h

theorem different_cases (hn : r ≠ s) (hg : (C.fullTriangles g).Nonempty) :
    C.BaseKey g r ∨ C.BaseKey g s := by
  obtain ⟨a, A⟩ := base_triangles_nonempty (hg.mono (D.third_lists h hn).1)
  rcases D.third_key h hn (.inr A) with he|he
  · exact .inl (he ▸ A)
  exact .inr (he ▸ A)

theorem old_partner (A : C.Primary e p r) :
    C.BasicSpoke e {e, p, r} ∨ ∃ T, C.CommonContact S T e p r := by
  rcases spoke_or_partner h D.single D.left A.basic with B|⟨T, hT, hn, hd⟩
  · exact .inl B
  obtain ⟨q, hq, hm⟩ := not_disjoint_iff.mp hd
  have he : e ∉ T := fun hh => hn (singleton_injective
    (h.feasible.owner hT D.single (by simpa using hh) (by simpa using D.left)))
  have hr : r ∉ T := fun hh => A.outer (mem_union_left _ (IsFeasible.single_sub hT hh))
  rw [mem_insert, mem_insert, mem_singleton] at hq
  have hp : q = p := (hq.resolve_left fun heq => he (heq ▸ hm)).resolve_right
    (fun heq => hr (heq ▸ hm))
  subst q
  exact .inr ⟨_, D.single, hT, hn.symm, D.left, hm, .inl A.outer, A.triangle⟩

include hinj
theorem oriented_cases (H : C.BaseKey g r) :
    (C.BaseKey g s ∧
      K.TailCost S S (86 - (2 * (27/4) + 18 + Requests.Offer.dispensableX.price))) ∨
    (∃ k, C.BaseKey e k ∧ C.baseTriangles f = ∅ ∧
      (C.fullTriangles e).card ≤ 2 ∧ K.HomeCost S (86 - differentDebit G F k)) ∨
    (C.fullTriangles e = C.basicTriangles e ∧ (C.fullTriangles g).card ≤ 1 ∧
      ((∃ T, C.BasicSpoke e T) ∨ ∃ T p, C.CommonContact S T e p r ∧
        ∃ b x a y, g = s(b, a) ∧ r = s(x, a) ∧ C.ShortMixed b x a y e p r ∧
          ∀ z side, Requests.Light C b x z side → z ≠ y)) := by
  by_cases hj : C.BaseKey g s
  · exact .inl ⟨hj, D.two_third_total h hinj K H hj⟩
  have hn := D.no_same h H
  obtain ⟨hl, _, he⟩ := D.different_growth h hinj hn H
  by_cases ha : ∃ k, C.BaseKey e k
  · obtain ⟨k, Q⟩ := ha
    exact .inr (.inl ⟨k, Q, D.no_other_base h hinj ⟨D.first.basic.1, H⟩ Q, he,
      D.changed_total h hinj K H Q⟩)
  have hfull : C.fullTriangles e = C.basicTriangles e := by
    refine Subset.antisymm (fun T ht => ?_) (C.basic_sub_full e)
    exact (mem_union.mp (hl ht)).resolve_right fun hh => ha (base_triangles_nonempty ⟨_, hh⟩)
  have hc : (C.fullTriangles g).card ≤ 1 := by
    refine (card_le_card (D.third_lists h hn).1).trans ?_
    rw [←C.card_baseKeys h D.single D.third]
    have hs : C.baseKeys g ⊆ {r} := by
      intro a hh
      rw [mem_singleton]
      have hq := C.mem_baseKeys.mp hh
      exact (D.third_key h hn (.inr hq)).resolve_right fun hs => hj (hs ▸ hq)
    exact (card_le_card hs).trans (by simp)
  refine .inr (.inr ⟨hfull, hc, ?_⟩)
  obtain ⟨p, P⟩ := D.first.basic.primary
  rcases D.old_partner h P with B|⟨T, W⟩
  · exact .inl ⟨_, B⟩
  exact .inr ⟨_, _, W, D.dprime h H W⟩

end ShortDuo
end Tuza.ColorPlan

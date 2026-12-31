import Tuza.TriplePatterns

/-! # One short addition and the possible fifth contact -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets
variable {p q d t b : Sym2 V} {U W Z : Edges V}

namespace TripleOne
variable (A : C.TripleOne S e f g r t)
include A

include h

theorem four (J : C.BaseKey f t) (hn : C.baseTriangles e = ∅) :
    ∃ T, C.PatternO S T := by
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,B⟩ := A.second.basic.primary
  obtain ⟨d,D⟩ := A.mid.basic.primary
  obtain ⟨a,b,E,ht,he⟩ := A.addition h J
  refine ⟨_,A.second_single h J B.basic,_,_,_,_,_,
     ⟨_,_,B.payment h H A.single A.right A.left A.fg.symm⟩,A.other_pair h D E ht,?_⟩
  intro T l k I
  have hl := I.2.2.1
  have hm := I.full
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · rw [A.long_list h J,hn,union_empty] at hm
    exact .inr (.inr (.inl (D.singleton (one_count A.single A.long A.mid) hm)))
  · rw [(A.short_lists h).1,he,mem_union,mem_singleton] at hm
    exact hm.elim (fun hh => .inr (.inl (H.singleton (one_count A.single A.left A.first) hh)))
      (fun hh => .inr (.inr (.inr hh)))
  rw [A.no_other_growth h J] at hm
  exact .inl (B.singleton (one_count A.single A.right A.second) hm)

theorem reduce (hn : ¬ C.IndependentList S) :
    C.RealDesignations S ∨
      ((C.BaseKey f t ∨ C.BaseKey g t) ∧ (C.baseTriangles e).Nonempty) := by
  by_cases hj : C.BaseKey f t ∨ C.BaseKey g t
  · by_cases hx : (C.baseTriangles e).Nonempty
    · exact .inr ⟨hj,hx⟩
    have he := not_nonempty_iff_eq_empty.mp hx
    rcases hj with hj|hj
    · exact .inl (.inr (.inl (A.four h hj he)))
    exact .inl (.inr (.inl (A.swap.four h hj he)))
  rw [not_or] at hj
  exact .inl (.inl (A.keep_pair h (A.unchanged h hj.1) (A.swap.unchanged h hj.2) hn))

end TripleOne

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

include h hi in
theorem reduce_page (hu : i ∈ X.pagePending) :
    C.ShortObstacle (X.entry i) ∨
    (∃ e f g r t, C.TripleOne (X.entry i) e f g r t ∧ C.BaseKey f t ∧ (C.baseTriangles e).Nonempty) ∨
    (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
    (∃ e f g k p d t, C.ThirdGrowth (X.entry i) e f g k ∧ C.SideBase (X.entry i) e g p d t ∧
      t ∉ extended G F ∧ C.fullTriangles g = {{g,p,t}}) ∨
    (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      (C.baseTriangles f).card ≤ 1 ∧ C.Primary f p k ∧
      (C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,k}) := by
  cases X.page_cases h hi hu with
  | ordinary H => exact .inl H
  | fan he A => exact False.elim ((mem_filter.mp hu).2 (X.fan_kept h hi he A))
  | three A =>
    have hn := (X.pending_facts (mem_filter.mp hu).1).2.2.1
    rcases A.reduce h hn with H|⟨J|J,hx⟩
    · exact .inl (X.page_obstacle h hu H)
    · exact .inr (.inl ⟨_,_,_,_,_,A,J,hx⟩)
    exact .inr (.inl ⟨_,_,_,_,_,A.swap,J,hx⟩)
  | two A => exact .inr (.inr (.inl ⟨_,_,_,_,_,A⟩))
  | third A B h₁ h₂ => exact .inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,_,A,B,h₁,h₂⟩)))
  | multiple he A h₁ => exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,he,A,h₁⟩))))
  | short A h₁ h₂ B H => exact .inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,A,h₁,h₂,B,H⟩))))

end RegularIndex
end
end Tuza.ColorPlan

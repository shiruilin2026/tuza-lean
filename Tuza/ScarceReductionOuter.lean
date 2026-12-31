import Tuza.ScarceOuter

/-! # Reduction to actual exterior P/O/M designations and exceptional sites -/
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

theorem outer_pair (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g) (hn : ¬ C.IndependentList S) :
    C.OuterDesignations S := by
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,J⟩ := A.second.basic.primary
  have ht : SinglePartner F S {f,p,r} := by_contra fun h => hn (.three A hf hg H.basic h)
  have hu : SinglePartner F S {g,q,r} := by_contra fun h => hn (.three A.swap hg hf J.basic h)
  refine .inl ⟨_,_,⟨ht,hu,_,_,h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long),
    ⟨_,_,H.payment h J A.single A.left A.right A.fg⟩,?_⟩,H.open_triad,J.open_triad⟩
  intro T d k I
  have hd := I.2.2.1
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with hd|rfl|rfl
  · exact .inl hd
  · exact .inr (.inl (H.singleton (one_count A.single A.left A.first) (hf ▸ I.full)))
  exact .inr (.inr (J.singleton (one_count A.single A.right A.second) (hg ▸ I.full)))

theorem outer_four (J : C.BaseKey f t) (hn : C.baseTriangles e = ∅) :
    C.OuterDesignations S := by
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,B⟩ := A.second.basic.primary
  obtain ⟨d,D⟩ := A.mid.basic.primary
  obtain ⟨a,b,E,ht,he⟩ := A.addition h J
  refine .inr (.inl ⟨_,⟨A.second_single h J B.basic,_,_,_,_,_,
     ⟨_,_,B.payment h H A.single A.right A.left A.fg.symm⟩,A.other_pair h D E ht,?_⟩,B.open_triad⟩)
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

theorem outer_reduce (hn : ¬ C.IndependentList S) :
    C.OuterDesignations S ∨
      ((C.BaseKey f t ∨ C.BaseKey g t) ∧ (C.baseTriangles e).Nonempty) := by
  by_cases hj : C.BaseKey f t ∨ C.BaseKey g t
  · by_cases hx : (C.baseTriangles e).Nonempty
    · exact .inr ⟨hj,hx⟩
    have he := not_nonempty_iff_eq_empty.mp hx
    rcases hj with hj|hj
    · exact .inl (A.outer_four h hj he)
    exact .inl (A.swap.outer_four h hj he)
  rw [not_or] at hj
  exact .inl (A.outer_pair h (A.unchanged h hj.1) (A.swap.unchanged h hj.2) hn)

end TripleOne

inductive OuterCase (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop where
  | ordinary : C.OuterDesignations S → C.OuterCase S
  | fan {o x y u : V} : S = tri o x y → C.ClassZ o x y u → C.OuterCase S
  | three {e f g k l : Sym2 V} : C.TripleOne S e f g k l → C.OuterCase S
  | two {e f g k l : Sym2 V} : C.ShortDuo S e f g k l → C.OuterCase S
  | third {e f g k p d t : Sym2 V} : C.ThirdGrowth S e f g k → C.SideBase S e g p d t →
      t ∉ extended G F → C.fullTriangles g = {{g,p,t}} → C.OuterCase S
  | multiple {u v x : V} : S = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.OuterCase S
  | short {e f g k p : Sym2 V} : C.ThirdGrowth S e f g k → C.fullTriangles g = ∅ →
      (C.baseTriangles f).card ≤ 1 → C.Primary f p k →
      C.OrdinarySpoke p ∨ SinglePartner F S {f,p,k} → C.OuterCase S

namespace OrderedLists
variable (D : C.OrderedLists a x y)
include D h

theorem outer_small (he : C.basicSize s(x,y) = 1) (hf : C.basicSize s(a,x) = 1) :
    C.OuterCase (tri a x y) := by
  have hn := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  have e : s(x,y) ∈ tri a x y := by simp [tri]
  have f : s(a,x) ∈ tri a x y := by simp [tri]
  have g := tip_edge a x y
  have ef : s(x,y) ≠ s(a,x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have eg : s(x,y) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have fg : s(a,x) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hh := D.short
  rcases (by omega : C.basicSize s(a,y) = 0 ∨ C.basicSize s(a,y) = 1) with hh|hh
  · obtain ⟨_,_,A⟩ := ShortDuo.of_counts D.single e f g ef eg fg he hf hh
    exact .two A
  obtain ⟨_,_,A|A|A⟩ := TripleOne.of_counts h D.single e f g ef eg fg he hf hh <;>
    exact .three A

theorem outer_short (he : 2 ≤ C.basicSize s(x,y)) (hf : C.basicSize s(a,x) = 1)
    (hg : C.basicSize s(a,y) = 0) : C.OuterCase (tri a x y) := by
  have ha : tri a x y = tri y x a := by rw [tri_rotate,tri_swap x y a]
  have hs : {tri y x a} ∈ F := ha ▸ D.single
  have he' : 2 ≤ (C.basicTriangles s(y,x)).card := by rw [Sym2.eq_swap]; exact he
  have hf' : (C.basicTriangles s(x,a)).card = 1 := by rw [Sym2.eq_swap]; exact hf
  have hg' : C.basicTriangles s(y,a) = ∅ := by rw [Sym2.eq_swap]; exact card_eq_zero.mp hg
  obtain ⟨k,A⟩ := ThirdGrowth.of_lengths h hs he' hf' hg' D.not_strong
  rw [← ha,Sym2.eq_swap (a := y) (b := x),Sym2.eq_swap (a := x) (b := a),
    Sym2.eq_swap (a := y) (b := a)] at A
  by_cases hx : (C.fullTriangles s(a,y)).Nonempty
  · obtain ⟨T,hT⟩ := hx
    obtain ⟨p,d,t,B,ho,_⟩ := A.from_third h hT
    exact .third A B ho (A.singleton h B)
  have hx' := not_nonempty_iff_eq_empty.mp hx
  by_cases hb : 2 ≤ (C.baseTriangles s(a,x)).card
  · exact .multiple (tri_swap_last a x y) ⟨by rw [tri_swap_last]; exact D.single,
      card_eq_zero.mp hg,hf,he',hb,D.not_strong⟩ hx'
  obtain ⟨p,B⟩ := A.basic.primary
  exact .short A hx' (by omega) B (B.other h A.single A.second)

end OrderedLists

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

include h hi

theorem outer_cases (hu : i ∈ X.pagePending) : C.OuterCase (X.entry i) := by
  obtain ⟨hu',hs,_,hY,_,ho,_⟩ := X.pending_facts (X.page_pending_sub hu)
  rcases X.weak_or_fan hu' with W|⟨o,x,y,u,he,A⟩
  case inr =>
    rcases A.cases_YZ h hi with ⟨P,Q,B,hne⟩|⟨hx,hy⟩
    · exact False.elim (hY ⟨_,o,x,y,u,P,Q,he,rfl,A.lengths,B,hne⟩)
    exact .fan he ⟨A,hx,hy⟩
  obtain ⟨a,x,y,he,D⟩ := W.ordered h
  have hl := D.long
  have hh := D.short
  by_cases hm : C.basicSize s(a,x) = 0
  · obtain ⟨_,_,_,A,_⟩ := D.scarce_cases h hi hm
    exact False.elim (hs (he.symm ▸ A.in_table h D.weak))
  by_cases hL : 2 ≤ C.basicSize s(x,y)
  case neg => exact he.symm ▸ D.outer_small h (by omega) (by omega)
  by_cases hw : 2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y)
  · have hq := D.outer_actual h hi hL hw
    rw [← he] at hq
    exact .ordinary (hq.resolve_left ho)
  exact he.symm ▸ D.outer_short h hL (by omega) (by omega)

theorem outer_pending (hu : i ∈ X.pagePending) :
    C.OuterDesignations (X.entry i) ∨
    (∃ e f g r t, C.TripleOne (X.entry i) e f g r t ∧ C.BaseKey f t ∧ (C.baseTriangles e).Nonempty) ∨
    (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
    (∃ e f g k p d t, C.ThirdGrowth (X.entry i) e f g k ∧ C.SideBase (X.entry i) e g p d t ∧
      t ∉ extended G F ∧ C.fullTriangles g = {{g,p,t}}) ∨
    (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      (C.baseTriangles f).card ≤ 1 ∧ C.Primary f p k ∧
      (C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,k}) := by
  cases X.outer_cases h hi hu with
  | ordinary H => exact .inl H
  | fan he A => exact False.elim ((mem_filter.mp hu).2 (X.fan_kept h hi he A))
  | three A =>
    have hn := (X.pending_facts (mem_filter.mp hu).1).2.2.1
    rcases A.outer_reduce h hn with H|⟨J|J,hx⟩
    · exact .inl (H)
    · exact .inr (.inl ⟨_,_,_,_,_,A,J,hx⟩)
    exact .inr (.inl ⟨_,_,_,_,_,A.swap,J,hx⟩)
  | two A => exact .inr (.inr (.inl ⟨_,_,_,_,_,A⟩))
  | third A B h₁ h₂ => exact .inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,_,A,B,h₁,h₂⟩)))
  | multiple he A h₁ => exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,he,A,h₁⟩))))
  | short A h₁ h₂ B H => exact .inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,A,h₁,h₂,B,H⟩))))

end RegularIndex
end
end Tuza.ColorPlan


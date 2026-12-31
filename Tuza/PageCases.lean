import Tuza.PageEstimate

/-! # What remains of the ordinary cases after simultaneous page selection
Only an actual designated contact facing a dispensable incidence can
account for an outstanding P, O or M site. -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W Z : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def WaitsForTail (C : ColorPlan G F) (S T : Finset (Sym2 V)) : Prop :=
  ∃ U, {U} ∈ F ∧ U ≠ S ∧ ∃ e f k, C.Incidence S T e k ∧ ¬ C.Dispensable S T ∧
    C.Incidence U T f k ∧ C.Dispensable U T

def ShortObstacle (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop :=
  (∃ T U, C.PatternP S T U ∧ (C.WaitsForTail S T ∨ C.WaitsForTail S U)) ∨
  (∃ T, C.PatternO S T ∧ C.WaitsForTail S T) ∨
  (∃ T U W Z e r, C.PatternM S T U W Z e r ∧ C.AtM S e ∧
     ¬ SinglePartner F S Z ∧ SinglePartner F S T ∧ C.WaitsForTail S T)

inductive PageCase (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop where
  | ordinary : C.ShortObstacle S → C.PageCase S
  | fan {o x y u : V} : S = tri o x y → C.ClassZ o x y u → C.PageCase S
  | three {e f g k l : Sym2 V} : C.TripleOne S e f g k l → C.PageCase S
  | two {e f g k l : Sym2 V} : C.ShortDuo S e f g k l → C.PageCase S
  | third {e f g k p d t : Sym2 V} : C.ThirdGrowth S e f g k → C.SideBase S e g p d t →
      t ∉ extended G F → C.fullTriangles g = {{g,p,t}} → C.PageCase S
  | multiple {u v x : V} : S = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.PageCase S
  | short {e f g k p : Sym2 V} : C.ThirdGrowth S e f g k → C.fullTriangles g = ∅ →
      (C.baseTriangles f).card ≤ 1 → C.Primary f p k →
      C.OrdinarySpoke p ∨ SinglePartner F S {f,p,k} → C.PageCase S

namespace OrderedLists
variable (D : C.OrderedLists a x y)
include D h

theorem small_page (he : C.basicSize s(x,y) = 1) (hf : C.basicSize s(a,x) = 1) :
    C.PageCase (tri a x y) := by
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

theorem short_page (he : 2 ≤ C.basicSize s(x,y)) (hf : C.basicSize s(a,x) = 1)
    (hg : C.basicSize s(a,y) = 0) : C.PageCase (tri a x y) := by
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

include h

theorem needs_opposite (hc : ¬ X.Cleared ∅ i T) : C.WaitsForTail (X.entry i) T := by
  unfold Cleared at hc
  push Not at hc
  obtain ⟨e,k,I,hd,⟨j,hj,hji,hm,hD⟩,_⟩ := hc
  have hne : X.entry j ≠ X.entry i := fun he => hji (X.entry.injective he)
  have hp : SinglePartner F (X.entry i) T := ⟨_,X.entry_single j,hne,hm⟩
  obtain ⟨l,hl,f,r,_,_,J⟩ := X.opposite_site h I hp
  obtain rfl := X.other_unique h I (X.incident_meets J) hl hm hji
  exact ⟨_,X.entry_single _,hne,_,_,_,I,hd,J,hD⟩

theorem page_obstacle (hu : i ∈ X.pagePending) (A : C.RealDesignations (X.entry i)) :
    C.ShortObstacle (X.entry i) := by
  have he := (mem_filter.mp hu).2
  rcases A with ⟨T,U,A⟩|⟨T,A⟩|⟨T,U,W,Z,e,r,A,B⟩
  · refine .inl ⟨_,_,A,?_⟩
    by_cases hT : X.Cleared ∅ i T
    · exact .inr (X.needs_opposite h fun hU => he (.inl ⟨_,_,A,hT,hU⟩))
    exact .inl (X.needs_opposite h hT)
  · exact .inr (.inl ⟨_,A,X.needs_opposite h fun hT => he (.inr (.inl ⟨_,A,hT⟩))⟩)
  have hz : ¬ SinglePartner F (X.entry i) Z :=
    fun hZ => he (.inr (.inr ⟨_,_,_,_,_,_,A,B,.inl hZ⟩))
  have ht := A.designation.2.resolve_left hz
  exact .inr (.inr ⟨_,_,_,_,_,_,A,B,hz,ht,X.needs_opposite h
    (fun hT => he (.inr (.inr ⟨_,_,_,_,_,_,A,B,.inr ⟨ht,hT⟩⟩)))⟩)

include hi in
theorem page_cases (hu : i ∈ X.pagePending) : C.PageCase (X.entry i) := by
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
  case neg => exact he.symm ▸ D.small_page h (by omega) (by omega)
  by_cases hw : 2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y)
  · have hq := D.actual h hi hL hw
    rw [← he] at hq
    exact .ordinary (X.page_obstacle h hu (hq.resolve_left ho))
  exact he.symm ▸ D.short_page h hL (by omega) (by omega)

end RegularIndex
end
end Tuza.ColorPlan

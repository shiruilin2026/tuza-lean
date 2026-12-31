import Tuza.OrdinaryPatterns

/-! # Orientation of the designations at the common-tip pattern (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
variable {U W Z R : Finset (Sym2 V)} {p q d t : Sym2 V}
    {X Y L M : Event V} {I : Type*} [Fintype I] [DecidableEq I]

include h

theorem pair_M (A : C.PayTogether T U r) (hs : {S} ∈ F) (he : e ∈ S)
    (hl : C.basicSize e = 2) (hb : ∀ k, ¬C.BaseKey e k)
    (hd : C.SingleListAt S e ∨
      ((SinglePartner F S T ∨ SinglePartner F S U) ∧ C.HasSingleContact S e))
    (H : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ g = e) :
    C.Designations S := by
  obtain ⟨W,Z,L,M,hlist,B⟩ := list_payment h hs he hl
  have he' := triangle_subset_edges G ((h.feasible.valid _ hs).subset (mem_singleton_self _)) he
  apply Or.inr
  apply Or.inr
  rcases hd with h₁|⟨h₁,V,hV,h₃⟩
  · exact ⟨T,U,W,Z,e,r,A,⟨L,M,B⟩,he',⟨h₁ W (by rw [hlist]; simp),
      .inl (h₁ Z (by rw [hlist]; simp))⟩,H,hb,hlist⟩
  have H' : ∀ ⦃R g k⦄, C.Incidence S R g k → R = U ∨ R = T ∨ g = e := by
    intro R g k I
    rcases H I with h|h|h <;> tauto
  have hlist' : C.basicTriangles e = {Z,W} := hlist.trans (pair_comm _ _)
  rw [hlist,mem_insert,mem_singleton] at hV
  rcases hV with rfl|rfl <;> rcases h₁ with h₁|h₁
  · exact ⟨T,U,_,_,e,r,A,⟨L,M,B⟩,he',⟨h₃,.inr h₁⟩,H,hb,hlist⟩
  · exact ⟨U,T,_,_,e,r,A.flip,⟨L,M,B⟩,he',⟨h₃,.inr h₁⟩,H',hb,hlist⟩
  · exact ⟨T,U,_,_,e,r,A,⟨M,L,B.flip⟩,he',⟨h₃,.inr h₁⟩,H,hb,hlist'⟩
  exact ⟨U,T,_,_,e,r,A.flip,⟨M,L,B.flip⟩,he',⟨h₃,.inr h₁⟩,H',hb,hlist'⟩

theorem ThreeLists.paired (D : C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) r r)
    (weak : C.Weak (tri a x y)) : C.Designations (tri a x y) := by
  obtain ⟨p,A⟩ := D.left.primary
  obtain ⟨q,B⟩ := D.right.primary
  have P := A.payment h B D.single D.first D.second D.fg
  have H : ∀ ⦃R g k⦄, C.Incidence (tri a x y) R g k →
      R = {s(a,x),p,r} ∨ R = {s(a,y),q,r} ∨ g = s(x,y) := by
    intro R g k I
    have hg := I.2.2.1
    rw [tri,mem_insert,mem_insert,mem_singleton,Sym2.eq_swap (a := y) (b := a)] at hg
    rcases hg with rfl|rfl|rfl
    · exact .inl (A.singleton (D.short_one h) (D.short_fixed h I).2)
    · exact .inr (.inr rfl)
    exact .inr (.inl (B.singleton (D.flip.short_one h) (D.flip.short_fixed h I).2))
  rcases paired_designations h D A B with ⟨ha,hb⟩|⟨hb,hd⟩
  · refine .inl ⟨_,_,ha,hb,s(x,y),r,triangle_subset_edges G
      ((h.feasible.valid _ D.single).subset (mem_singleton_self _)) D.long,⟨_,_,P⟩,?_⟩
    intro R g k I
    rcases H I with hh|hh|hh <;> tauto
  exact pair_M h ⟨_,_,P⟩ D.single D.long (D.weak_long h weak) hb hd H

end
end Tuza.ColorPlan

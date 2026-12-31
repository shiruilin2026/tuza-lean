import Tuza.PaymentPair

/-! # The contact patterns at P, O and M (§14) -/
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

def PayTogether (C : ColorPlan G F) (T U : Finset (Sym2 V)) (r : Sym2 V) :=
  ∃ X Y, C.PaymentPair T U r X Y

theorem PayTogether.flip (D : C.PayTogether T U r) : C.PayTogether U T r := by
  obtain ⟨_,_,D⟩ := D
  exact ⟨_,_,D.flip⟩

structure PatternP (C : ColorPlan G F) (S T U : Finset (Sym2 V)) : Prop where
  first : SinglePartner F S T
  second : SinglePartner F S U
  rules : ∃ e r, e ∈ G.edgeSet ∧ C.PayTogether T U r ∧
    ∀ ⦃W g k⦄, C.Incidence S W g k → g = e ∨ W = T ∨ W = U

structure PatternO (C : ColorPlan G F) (S T : Finset (Sym2 V)) : Prop where
  designated : SinglePartner F S T
  rules : ∃ r t U W Z, C.PayTogether T U r ∧ C.PayTogether W Z t ∧
    ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ R = W ∨ R = Z

structure PatternM (C : ColorPlan G F) (S T U W Z : Finset (Sym2 V)) (e r : Sym2 V) : Prop where
  short : C.PayTogether T U r
  long : C.PayTogether W Z e
  edge : e ∈ G.edgeSet
  designation : SinglePartner F S W ∧ (SinglePartner F S Z ∨ SinglePartner F S T)
  paid : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ g = e
  base : ∀ k, ¬C.BaseKey e k
  lists : C.basicTriangles e = {W,Z}

def Designations (C : ColorPlan G F) (S : Finset (Sym2 V)) :=
  (∃ T U, C.PatternP S T U) ∨ (∃ T, C.PatternO S T) ∨
    (∃ T U W Z e r, C.PatternM S T U W Z e r)

theorem four_patterns (A : C.PayTogether T U r) (B : C.PayTogether W Z t)
    (hd : SinglePartner F S T ∨ SinglePartner F S U ∨ SinglePartner F S W ∨ SinglePartner F S Z)
    (H : ∀ ⦃R g k⦄, C.Incidence S R g k → R = T ∨ R = U ∨ R = W ∨ R = Z) :
    C.Designations S := by
  apply Or.inr
  apply Or.inl
  rcases hd with hd|hd|hd|hd
  · exact ⟨T,hd,r,t,U,W,Z,A,B,H⟩
  · refine ⟨U,hd,r,t,T,W,Z,A.flip,B,?_⟩
    intro R g k I
    rcases H I with h|h|h|h <;> tauto
  · refine ⟨W,hd,t,r,Z,T,U,B,A,?_⟩
    intro R g k I
    rcases H I with h|h|h|h <;> tauto
  refine ⟨Z,hd,t,r,W,T,U,B.flip,A,?_⟩
  intro R g k I
  rcases H I with h|h|h|h <;> tauto

include h

theorem single_pair_P (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S) (hl : C.basicSize e = 2)
    (H : C.StableList S e) (A : C.SingleListAt S e)
    (hh : ∀ ⦃R g k⦄, C.Incidence S R g k → g = e ∨ g = f) : C.Designations S := by
  obtain ⟨T,U,X,Y,hh',D⟩ := list_payment h hs he hl
  have hT : T ∈ C.basicTriangles e := by rw [hh']; simp
  have hU : U ∈ C.basicTriangles e := by rw [hh']; simp
  refine .inl ⟨T,U,A T hT,A U hU,f,e,triangle_subset_edges G
    ((h.feasible.valid _ hs).subset (mem_singleton_self _)) hf,⟨X,Y,D⟩,?_⟩
  intro R g k I
  rcases hh I with rfl|rfl
  · exact .inr (by simpa only [hh',mem_insert,mem_singleton] using H I)
  exact .inl rfl

theorem disjoint_O (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S)
    (hl : C.basicSize e = 2) (hl' : C.basicSize f = 2)
    (A : C.StableList S e) (B : C.StableList S f)
    (hd : C.HasSingleContact S e ∨ C.HasSingleContact S f)
    (hh : ∀ ⦃R g k⦄, C.Incidence S R g k → g = e ∨ g = f) : C.Designations S := by
  obtain ⟨T,U,X,Y,he',D⟩ := list_payment h hs he hl
  obtain ⟨W,Z,L,M,hf',E⟩ := list_payment h hs hf hl'
  apply four_patterns (T := T) (U := U) (W := W) (Z := Z)
    (r := e) (t := f) ⟨X,Y,D⟩ ⟨L,M,E⟩
  · rcases hd with ⟨R,hR,hd⟩|⟨R,hR,hd⟩
    · rw [he',mem_insert,mem_singleton] at hR
      rcases hR with rfl|rfl <;> tauto
    rw [hf',mem_insert,mem_singleton] at hR
    rcases hR with rfl|rfl <;> tauto
  intro R g k I
  rcases hh I with rfl|rfl
  · have H := A I
    rw [he',mem_insert,mem_singleton] at H
    tauto
  exact .inr (.inr (by simpa only [hf',mem_insert,mem_singleton] using B I))

end
end Tuza.ColorPlan

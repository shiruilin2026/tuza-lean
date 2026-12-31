import Tuza.OrdinaryPaired

/-! # Exhaustion of the wide weak patterns (§14) -/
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

theorem Primary.both (A : C.Primary e p k) (B : C.Primary e q l)
    (hs : {S} ∈ F) (he : e ∈ S) (hne : k ≠ l) (hl : C.basicSize e = 2) :
    C.basicTriangles e = {{e,p,k},{e,q,l}} := by
  have hn : ({e,p,k} : Finset _) ≠ {e,q,l} := fun heq =>
    hne ((C.basic_triangle_iff hs he A.triangle B.triangle rfl rfl
      (mem_sdiff.mp B.partner).1 A.outer).mpr heq)
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨A.basic,B.basic⟩
  rw [card_pair hn]
  exact hl.le

include h

theorem ThreeLists.divided (D : C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) k l)
    (hne : k ≠ l) : C.Designations (tri a x y) := by
  obtain ⟨p,A⟩ := D.left.primary
  obtain ⟨q,B⟩ := D.right.primary
  obtain ⟨d,U⟩ := (D.both h hne).1.primary
  obtain ⟨t,V⟩ := (D.both h hne).2.primary
  have H := U.both V D.single D.long hne (D.long_two h hne)
  have P := A.payment h U D.single D.first D.long D.ef.symm
  have Q := B.payment h V D.single D.second D.long D.eg.symm
  refine four_patterns ⟨_,_,P⟩ ⟨_,_,Q⟩ ?_ ?_
  · rcases D.designation h with ⟨T,hT,ht⟩|⟨T,hT,ht⟩
    · rw [A.singleton (D.short_one h) hT] at ht
      exact .inl ht
    rw [H,mem_insert,mem_singleton] at hT
    rcases hT with rfl|rfl <;> tauto
  intro R g m I
  have hg := I.2.2.1
  rw [tri,mem_insert,mem_insert,mem_singleton,Sym2.eq_swap (a := y) (b := a)] at hg
  rcases hg with rfl|rfl|rfl
  · exact .inl (A.singleton (D.short_one h) (D.short_fixed h I).2)
  · have hR := D.long_fixed h hne I
    rw [H,mem_insert,mem_singleton] at hR
    tauto
  exact .inr (.inr (.inl (B.singleton (D.flip.short_one h) (D.flip.short_fixed h I).2)))

include hi

theorem OrderedLists.wide (D : C.OrderedLists a x y) (hf : 2 ≤ C.basicSize s(a,x)) :
    C.Overlapping (tri a x y) ∨ C.Designations (tri a x y) := by
  obtain ⟨h₁,h₂,_⟩ := D.big_pair hf
  have he : s(a,x) ∈ tri a x y := by simp [tri]
  have hg : s(x,y) ∈ tri a x y := by simp [tri]
  have HH : ∀ ⦃R g k⦄, C.Incidence (tri a x y) R g k → g = s(a,x) ∨ g = s(x,y) := by
    intro R g k I
    have hh := I.2.2.1
    rw [tri,mem_insert,mem_insert,mem_singleton,Sym2.eq_swap (a := y) (b := a)] at hh
    rcases hh with h₃|h₃|h₃
    · exact .inl h₃
    · exact .inr h₃
    exact False.elim (D.empty_full h hi hf ⟨R,k,h₃ ▸ I⟩)
  rcases D.two_pair h hf with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  · by_cases hd : Disjoint (C.basicTips a x) (C.basicTips y x)
    · exact .inr (disjoint_O h D.single he hg h₁ h₂ A B
        (disjoint_designation h D.single h₁ h₂ hd) HH)
    exact .inl (D.overlap h hi hf A B hd)
  · exact .inr (single_pair_P h D.single hg he h₂ A B fun _ _ _ I => (HH I).symm)
  exact .inr (single_pair_P h D.single he hg h₁ A B HH)

theorem OrderedLists.large (D : C.OrderedLists a x y) (hl : 2 ≤ C.basicSize s(x,y))
    (hw : 2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y)) :
    C.Overlapping (tri a x y) ∨ C.Designations (tri a x y) := by
  rcases hw with hw|hw
  · exact D.wide h hi hw
  obtain ⟨k,l,A⟩ := D.three h hl hw
  by_cases hk : k = l
  · subst l
    exact .inr (A.paired h D.weak)
  exact .inr (A.divided h hk)

end
end Tuza.ColorPlan

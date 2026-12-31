import Tuza.OptionInput

/-! # Exclusions at the two additional priority sets (§9.2)

For an endpoint in U', the only surviving case is an issued
adjacency with all added bases marked. For the other four classes
only the matching within L survives at a P or L endpoint.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def MarkedAdditions (C : ColorPlan G F) (T : Finset (Sym2 V)) (g : Sym2 V) : Prop :=
  ∀ ⦃p q d l⦄, C.SideBase T g p q d l → l ∈ C.marks

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (B : C.Giant T g k n b s j)
include J B h

theorem issued_option (hst : s = t) (D : C.SideBase T g p q d l)
    (hl : l ∉ extended G F) : l ≠ t ∧ p = k := by
  subst s
  have ho : C.ExteriorOption p l := ⟨hl,q,d,l,D.call,.inl ⟨hl,rfl⟩,D.red,D.triangle⟩
  have hne : l ≠ t := by
    intro heq
    subst l
    by_cases hpk : p = k
    · subst p
      exact C.basic_not_base h J.right B.second B.basic ho.2
    have hj : C.BasicKey g t :=
      ⟨J.outer,f,C.single_nonbase h.feasible J.left J.first,J.flip.contact⟩
    exact C.exterior_pair h J.right J.second D.edge B.second D.other.symm
      (B.distinct h.feasible).1 hpk hj.any (.inr ho.2) B.basic.any J.outer
  exact ⟨hne,B.side_on D hne⟩

include hinj
theorem L_giant (A : C.PriorityL S f e r) : s = t ∧ C.MarkedAdditions T g := by
  have hst := J.L_issues h hinj A B
  refine ⟨hst,?_⟩
  intro p q d l D
  exact D.red.resolve_left fun hl => (J.issued_option h B hst D hl).1
    (J.force_L_red h hinj A D.edge D.other
      ⟨hl,q,d,l,D.call,.inl ⟨hl,rfl⟩,D.red,D.triangle⟩)

theorem P_giant (A : C.PriorityP S f) : s = t ∧ C.MarkedAdditions T g := by
  have hst := J.P_issues h hinj A B
  refine ⟨hst,?_⟩
  intro p q d l D
  apply D.red.resolve_left
  intro hl
  obtain ⟨hne,rfl⟩ := J.issued_option h B hst D hl
  subst s
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨_,_,_,R⟩ := A.rows h.feasible J hn
  have hside := (B.side h.feasible).side
  have hk : p = s(w, y) := by
    obtain ⟨z,hzk,hzt⟩ := common_vertex_in_triangle B.triangle
      (by simp : p ∈ _) (by simp : s(v, w) ∈ _)
    rcases hside with hh|hh
    · rw [hh,Sym2.mem_iff] at hzk
      rw [Sym2.mem_iff] at hzt
      simp at hn
      grind only
    exact hh
  subst p
  exact R.other_side h hinj ⟨hl,q,d,l,D.call,.inl ⟨hl,rfl⟩,D.red,D.triangle⟩ hne

end PriorityJoin
end Tuza.ColorPlan

import Tuza.TripleExtra
import Tuza.ThirdDispensable

/-! # The two certifying bases leave one basic request at a five-contact site -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets
variable {p q d t b : Sym2 V} {U W Z : Edges V}

namespace TripleOne
variable (A : C.TripleOne S e f g r t)
include A h


theorem right_disp (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty)
    (H : T ∈ C.basicTriangles g) (hc : C.Contact T) : C.Dispensable S T := by
  obtain ⟨k,E⟩ := base_triangles_nonempty hb
  have hk := A.long_key h E
  obtain ⟨p,b,l,hp,hl,hr,ht⟩ := E
  obtain ⟨q,d,j,hq,hj,hr',ht'⟩ := J
  have D : C.SideBase S g e p b l := ⟨A.long,A.eg,ht,hp,hr⟩
  have Y : C.SideBase S g f q d j := ⟨A.left,A.fg,ht',hq,hr'⟩
  have K := D.at_single h.feasible A.single hl
  have L := Y.at_single h.feasible A.single hj
  have F : C.Incidence S T g r := by
    obtain ⟨a,ha,rfl⟩ := A.second.only H
    exact ⟨(C.mem_basicTriangles.mp H).1,hc,A.right,
      C.single_edge_blue h.feasible A.single A.right,a,C.nonbase_blue ha,r,.inl A.second.basic.1,
      .inl ⟨A.second.basic.1,rfl⟩,rfl⟩
  let κ (i : S) := if i.val = e then k else if i.val = f then t else r
  let P (i : S) := if i.val = e then ({e,p,l} : Edges V) else if i.val = f then {f,q,j} else T
  have hh (i : S) : (i.val = e ∧ κ i = k ∧ P i = {e,p,l}) ∨
      (i.val = f ∧ κ i = t ∧ P i = {f,q,j}) ∨ (i.val = g ∧ κ i = r ∧ P i = T) := by
    have he : i.val ∈ ({e,f,g} : Edges V) := (A.edges_eq h) ▸ i.property
    rw [mem_insert,mem_insert,mem_singleton] at he
    rcases he with he|he|he <;> simp [κ,P,he,A.ef.symm,A.eg.symm,A.fg.symm]
  refine ⟨A.second_single h ⟨_,_,_,hq,hj,hr',ht'⟩ H,P,κ,⟨?_,?_⟩,
    ⟨g,A.right⟩,by simp [P,A.eg.symm,A.fg.symm]⟩
  · intro i j hij
    apply Subtype.ext
    have hi := hh i
    have hj := hh j
    have hd := A.distinct h
    grind only
  intro i
  rcases hh i with ⟨hi,hk,hh⟩|⟨hi,hk,hh⟩|⟨hi,hk,hh⟩ <;> rw [hi,hk,hh] <;> assumption

end TripleOne
end
end Tuza.ColorPlan

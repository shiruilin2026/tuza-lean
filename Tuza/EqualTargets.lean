import Tuza.EqualArms

/-! # Opposite pages and uniqueness on equal-red edges -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

theorem SideBase.misses_single (U : C.SideBase S f e q d l)
    (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (hu : u ∈ d) :
    ¬ OnGroup {S} u := by
  obtain ⟨j,hj,hqj,hdj⟩ := U.call.source (show F \ C.B ⊆ F from sdiff_subset)
  exact hf.input_off_single hs hj hqj hdj U.edge U.triangle (by simp) (by simp) hu

theorem SideBase.input_at_red (U : C.SideBase S f e q d l)
    (hf : IsFeasible (triangles G) F) (A : C.Giant S f e m a r i)
    (hd : ¬ Apart r d) : ∀ x ∈ d, OnGroup i x := by
  obtain ⟨u,v,w,rfl,rfl,rfl,_⟩ := named_contact A.triangle rfl
  obtain ⟨j,hj,hqj,hdj⟩ := U.call.source (show F \ C.B ⊆ F from sdiff_subset)
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  have hvalid := hf.valid _ hj
  have hw : w ∈ d := by
    unfold Apart at hd
    push Not at hd
    obtain ⟨z,hz,hzd⟩ := hd
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact (U.misses_single hf A.single hzd ⟨_,by simpa using A.second,by simp⟩).elim
    exact hzd
  obtain ⟨z,hz,hzq⟩ := common_vertex_in_triangle U.triangle
    (by simp : s(u,v) ∈ _) (by simp : q ∈ _)
  have hsp := (hvalid.base_to_tip hc hqj hdj hzq hw).2
  have heq : j = i := by
    rcases Sym2.mem_iff.mp hz with hz|hz
    · rw [hz] at hsp
      exact hf.owner hj (mem_sdiff.mp (mem_filter.mp A.book).1).1 hsp A.spoke
    rw [hz] at hsp
    exact (A.outer (mem_union_left _ (support_subset_occupied hj hsp))).elim
  rw [← heq]
  exact (mem_closings.mp hdj).2.2

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
    (A : C.Giant S f e m a r i) (B : C.Giant T g k n b r j) (hrt : r ≠ t)
include h J A B hrt

theorem equal_target (U : C.SideBase S f p q d l) : d ∈ support j := by
  have hh := J.equal_position h A B hrt U
  exact J.base_target h U B hh.2.2 hrt hh.2.1

theorem equal_opposite (U : C.SideBase S f p q d l) : p = e ∧ C.Opposed d b := by
  obtain ⟨rfl,hl,hlt⟩ := J.equal_position h A B hrt U
  refine ⟨rfl,?_⟩
  rcases J.base_against_spoke h U B hlt hrt hl with rfl|H
  · obtain ⟨v,hvr,hvb⟩ := common_vertex_in_triangle B.triangle
      (by simp : r ∈ _) (by simp : d ∈ _)
    have hall := U.input_at_red h.feasible A (fun hh => hh v hvr hvb)
    obtain ⟨k',q',d',r',X⟩ := B.side_exists h.feasible
    have hd := J.flip.equal_target h B A hrt X
    have heq := (J.flip.equal_position h B A hrt X).1
    subst k'
    obtain ⟨x,hx,hxb⟩ := common_vertex_in_triangle B.triangle
      (by simp : k ∈ _) (by simp : d ∈ _)
    exact (X.call.ordinary_target h B.single X.edge X.red X.triangle A.book hd
      (.inl hx) (hall x hxb)).elim
  exact H

include hinj in
theorem equal_unique : ∃ X ∈ C.baseTriangles e, ∀ p ∈ S, p ≠ f →
    ∀ Y ∈ C.baseTriangles p, p = e ∧ Y = X := by
  obtain ⟨p,q,d,l,U⟩ := A.side_exists h.feasible
  obtain ⟨rfl,ho⟩ := J.equal_opposite h A B hrt U
  refine ⟨_,U.member,?_⟩
  intro k' hk' hne Y hy
  obtain ⟨q',d',l',V,rfl⟩ := SideBase.of_member hk' hne hy
  obtain ⟨rfl,ho'⟩ := J.equal_opposite h A B hrt V
  refine ⟨rfl,?_⟩
  by_contra hne'
  have hd := C.same_edge_inputs h hinj V.triangle U.triangle hne' rfl rfl V.call U.call U.red
  exact Clashes.meet h.feasible B.off (.inl ho'.flip) (.inl ho.flip) hd

end PriorityJoin
end Tuza.ColorPlan


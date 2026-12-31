import Tuza.MultipleInput

/-! # Two separate exterior options opposite an arbitrary basic spoke (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h

theorem high_input_ne (A : C.SideBase S f e a d r) (B : C.SideContact T g k b s)
    (ha : r ∉ extended G F) (hb : C.OrdinarySpoke b) (hs : s ∉ extended G F)
    (h₂ : Two (C.BaseKey e)) : d ≠ b := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rintro rfl
  obtain ⟨q,p,c,rfl,rfl,rfl,_⟩ := named_contact B.triangle rfl
  have hc : c ≠ u ∧ c ≠ v ∧ c ≠ x := by
    have hmiss := A.misses_single h.feasible J.left (by simp : c ∈ s(q,c))
    exact ⟨fun he => hmiss ⟨_,by simpa using J.first,by simp [he]⟩,
      fun he => hmiss ⟨_,by simpa using J.first,by simp [he]⟩,
      fun he => hmiss ⟨_,by simpa using tip_edge u v x,by simp [he]⟩⟩
  have hk := B.side
  simp only [OffPriority,Sym2.eq_iff] at hk
  have hqu : q ≠ u := fun hh => A.misses_single h.feasible J.left (by simp : q ∈ s(q,c))
    ⟨_,by simpa using J.first,by simp [hh]⟩
  obtain ⟨z,hze,hza⟩ := common_vertex_in_triangle A.triangle
    (by simp : e ∈ _) (by simp : a ∈ _)
  obtain ⟨δ,rfl⟩ := mk_from_mem hza
  have hz := endpoint_of_tri A.edge hze
  obtain ⟨W,hout⟩ := A.call.leg h.feasible hza (by simp : q ∈ s(q,c))
  obtain ⟨Z,_⟩ := A.call.leg h.feasible hza (by simp : c ∈ s(q,c))
  have htri := (h.feasible.valid _ J.left).subset (mem_singleton_self _)
  have hcross := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
  have hpc := triangle_subset_edges G B.triangle (by simp : s(p,c) ∈ _)
  by_cases hqw : q = w
  · subst q
    have hzv : z ≠ v := fun hh => C.red_out h.feasible (r := s(v,w)) (.inl J.outer)
      (hh ▸ (mem_sdiff.mp W.nonbase).1)
    exact A.high_cone h J.left ha h₂ (triangle_ends htri A.edge J.first hze
      (by simp : v ∈ s(u,v)) hzv) (by simp) hcross J.outer
  have hqy : q = y := by grind only
  subst q
  have hzu : z ≠ u := by
    intro hh
    exact W.off_ordinary_core (mem_biUnion.mpr ⟨_,C.single_ordinary J.right,
      by simpa [hh] using tip_edge u w y⟩)
  by_cases hpu : p = u
  · subst p
    exact A.high_cone h J.left ha h₂ (triangle_ends htri A.edge J.first hze
      (by simp : u ∈ s(u,v)) hzu) (by simp) hpc hs
  have hpw : p = w := by grind only
  subst p
  have hzv : z ≠ v := by
    intro hh
    subst z
    have ht := triangle_mem G (show G.Adj v w from hcross) (show G.Adj w c from hpc)
      (Z.adj h.feasible).symm
    rw [book_sides,insert_comm] at ht
    exact C.no_two_loose h Z.nonbase ht (.inl ⟨J.outer,rfl⟩) (.inl ⟨hs,rfl⟩)
  have hzx : z = x := by grind only
  subst z
  rw [Sym2.eq_swap (a := y) (b := w)] at B
  obtain ⟨j,hj,hsp,_⟩ := id hb
  exact J.high_corner h hn B hj hsp hs hb hc W (hout j hj hsp)

include hinj in
theorem two_exterior (A : C.SideBase S f e a d r) (A' : C.SideBase S f e a' d' r')
    (B : C.SideContact T g k b s) (hs : s ∉ extended G F)
    (hb : C.OrdinarySpoke b ∨ ∃ l, C.Calls b l) (hst : s ≠ t)
    (ha : Retained t b s a r) (ha' : Retained t b s a' r')
    (hr : r ∉ extended G F) (hr' : r' ∉ extended G F) (hne : r ≠ r') : False := by
  have hd := A.apart h hinj A' hr hr' hne
  rcases hb with hb|⟨l,hl⟩
  · have h₂ : Two (C.BaseKey e) := ⟨r,r',(A.exterior hr).2,(A'.exterior hr').2,hne⟩
    have M := J.requests h A.contact B hs ha.join hst ha.fixed ha.base
    have M' := J.requests h A'.contact B hs ha'.join hst ha'.fixed ha'.base
    have H := M.base_spoke h A.call hb (A.separate h J.left) (J.high_input_ne h A B hr hb hs h₂)
    have H' := M'.base_spoke h A'.call hb (A'.separate h J.left) (J.high_input_ne h A' B hr' hb hs h₂)
    exact Clashes.meet h.feasible hb.off_ordinary_core (.inl H.flip) (.inl H'.flip) hd
  exact J.no_two_retained h hinj A A' ⟨B.edge,B.other,B.triangle,hl,B.red⟩ hs hst
    ha ha' hd (.inl hne)

end PriorityJoin
end Tuza.ColorPlan

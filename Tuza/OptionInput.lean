import Tuza.OptionSpoke

/-! # An option input cannot be the requested short spoke (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    {u v w x y c z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h

theorem option_input_ne (A : C.SideBase S f e a d r) (B : C.Giant T g k n b s j)
    (X : C.NoBasicOff S f) (Y : C.NoBasicSpoke S) (hst : s ≠ t) : d ≠ b := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rintro rfl
  obtain ⟨q,p,c,rfl,rfl,rfl,_⟩ := named_contact B.triangle rfl
  have D := B.side h.feasible
  have hc := J.fixed_tip_out h D hn X B.outer hst (by simp : c ∈ s(q, c)) (by simp)
  have hk := D.side
  simp only [OffPriority,Sym2.eq_iff] at hk
  have hqu : q ≠ u := fun hh => A.misses_single h.feasible J.left (by simp : q ∈ s(q, c))
    ⟨_,by simpa using J.first,by simp [hh]⟩
  obtain ⟨z,hze,hza⟩ := common_vertex_in_triangle A.triangle
    (by simp : e ∈ _) (by simp : a ∈ _)
  have hz := endpoint_of_tri A.edge hze
  obtain ⟨W,hout⟩ := A.call.leg h.feasible hza (by simp : q ∈ s(q, c))
  obtain ⟨Z,_⟩ := A.call.leg h.feasible hza (by simp : c ∈ s(q, c))
  have htri := (h.feasible.valid _ J.left).subset (mem_singleton_self _)
  have hcross := triangle_subset_edges G J.contact (by simp : s(v, w) ∈ _)
  have hpc := triangle_subset_edges G B.triangle (by simp : s(p, c) ∈ _)
  have hred := B.outer
  by_cases hqw : q = w
  · subst q
    have hzv : z ≠ v := fun hh => C.red_out h.feasible (r := s(v, w)) (.inl J.outer)
      (hh ▸ (mem_sdiff.mp W.nonbase).1)
    exact Y.cone h.feasible J.left (triangle_ends htri A.edge J.first hze
      (by simp : v ∈ s(u, v)) hzv) W hcross J.outer
  have hqy : q = y := by grind only
  subst q
  have hzu : z ≠ u := by
    intro hh
    exact W.off_ordinary_core (mem_biUnion.mpr ⟨_,C.single_ordinary J.right,
      by simpa [hh] using tip_edge u w y⟩)
  by_cases hpu : p = u
  · subst p
    exact Y.cone h.feasible J.left (triangle_ends htri A.edge J.first hze
      (by simp : u ∈ s(u, v)) hzu) Z hpc hred
  have hpw : p = w := by grind only
  subst p
  have hzv : z ≠ v := by
    intro hh
    subst z
    obtain ⟨_,hi,hv,_⟩ := id Z
    have hvc : G.Adj v c := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 hv
    have ht := triangle_mem G (show G.Adj v w from hcross) (show G.Adj w c from hpc) hvc.symm
    rw [book_sides,insert_comm] at ht
    exact C.no_two_loose h Z.nonbase ht (k := s(v, w)) (l := s(w, c))
      (.inl ⟨J.outer,rfl⟩) (.inl ⟨hred,rfl⟩)
  have hzx : z = x := by grind only
  subst z
  rw [Sym2.eq_swap (a := y) (b := w)] at B
  exact J.spoke_corner h hn B hc W (hout j B.book B.spoke)

include hinj in
theorem L_issues (A : C.PriorityL S f e r) (B : C.Giant T g k n b s j) : s = t := by
  by_contra hst
  have X := A.empty
  have Y := NoBasicSpoke.of_partners h.feasible J.left X
    (fun _ ht => A.single_partner h J.left J.first ht)
  have P := J.fixed_room h (B.side h.feasible) X B.outer hst A.side A.diff
  obtain ⟨_,_,_,_,_,_,H,H',h₁,h₂,hd,_⟩ := P.pair h hinj A.side A.diff A.options
  exact J.no_two_at_spoke h H H' B hst h₁ h₂ hd (J.option_input_ne h H B X Y hst)
    (J.option_input_ne h H' B X Y hst)

include hinj in
theorem P_issues (A : C.PriorityP S f) (B : C.Giant T g k n b s j) : s = t := by
  by_contra hst
  have X := A.empty
  have Y := NoBasicSpoke.of_partners h.feasible J.left X
    (fun _ ht => A.single_partner h J.left J.first ht)
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨c,d,l,R⟩ := A.rows h.feasible J hn
  have hne : s(x, c) ≠ s := by
    intro he
    obtain ⟨z,hzk,hzs⟩ := common_vertex_in_triangle B.triangle
      (by simp : k ∈ _) (by simp : s ∈ _)
    exact (R.misses h.feasible B.second).1 z hzk (he.symm ▸ hzs)
  exact J.no_two_at_spoke h R.left R.right B hst
    ⟨R.away,hne,R.left.no_spoke B.ordinary⟩ ⟨R.away,hne,R.right.no_spoke B.ordinary⟩
    (R.inputs h.feasible hinj) (J.option_input_ne h R.left B X Y hst)
    (J.option_input_ne h R.right B X Y hst)

end PriorityJoin
end Tuza.ColorPlan

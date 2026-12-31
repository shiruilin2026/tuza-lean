import Tuza.ScarceBatch
import Tuza.ShortPool

/-! # The option versus spoke exchange for arbitrary short contacts (§20)

The input and corner arguments of §9.2 use only the short spoke,
so they also hold if a giant's additional base is missing.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n a' d' r' : Sym2 V}
    {u v w x y c z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (hn : [u, v, w, x, y].Nodup)
    (B : C.ShortSpoke (tri u w y) s(u, w) s(w, y) s(y, c) s(w, c) j)
include h J hn B

/-- The exceptional placement of the input gives a third insertion
uxy, using one spoke in each of two different books. -/
theorem short_corner (hc : c ≠ u ∧ c ≠ v ∧ c ≠ x)
    (hw : C.OrdinarySpoke s(x, y)) (hoff : s(x, y) ∉ support j) : False := by
  obtain ⟨i,hi,hxy,_⟩ := id hw
  have hx : G.Adj u x := triangle_subset_edges G
    ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) (tip_edge _ _ _)
  have hy : G.Adj u y := triangle_subset_edges G
    ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) (tip_edge _ _ _)
  have hxy' : G.Adj x y := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 hxy
  have hY := triangle_mem G hx hxy' hy.symm
  have hD : c ≠ w ∧ c ≠ y := by
    have h₁ := (show G.Adj y c from triangle_subset_edges G B.triangle (by simp : s(y, c) ∈ _)).ne
    have h₂ := (show G.Adj w c from triangle_subset_edges G B.triangle (by simp : s(w, c) ∈ _)).ne
    exact ⟨h₂.symm,h₁.symm⟩
  let D : GroupFamily (Sym2 V) := {{tri u v x},{tri u w y}}
  let W : Finset (Sym2 V) := {s(u, v),s(u, w),s(v, w)}
  let X : Finset (Sym2 V) := {s(w, y),s(y, c),s(w, c)}
  have hd := hn
  simp at hd
  have hxw : Disjoint W X := by
    simp only [W,X,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  have hyw : Disjoint W (tri u x y) := by
    simp only [W,book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  have hyx : Disjoint X (tri u x y) := by
    simp only [X,book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  obtain ⟨hp,hcard⟩ := three_disjoint J.contact B.triangle hY hxw hyw hyx
  have scoreD : score D = 6 := by
    have hsne : {tri u v x} ≠ ({tri u w y} : PageGroup _) := by
      intro he
      exact disjoint_left.mp (J.separate h.feasible) J.first (singleton_injective he ▸ J.first)
    simp [D,score,books,hsne]
  have A : C.MergedRequests D {W,X,tri u x y} s(x, y) s(y, c) s(w, c) := by
    refine ⟨⟨insert_subset (C.single_ordinary J.left)
      (singleton_subset_iff.mpr (C.single_ordinary J.right)),by simp [D]⟩,hp,?_,.inl B.outer,?_⟩
    · rw [scoreD]
      change ({W,X,tri u x y} : Finset _).card = 3 at hcard
      rw [hcard]
    intro z hz hz'
    have hnw := ne_of_mem_of_not_mem hz' J.outer
    simp only [D,W,X,biUnion_insert,singleton_biUnion,id_eq,occupied,mem_insert,
      mem_singleton,mem_union,support_singleton,book_sides] at hz ⊢
    grind only
  exact hoff ((A.spokes h hw B.ordinary).at_book h.feasible B.book B.spoke).1

end PriorityJoin

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h

theorem short_input_ne (A : C.SideBase S f e a d r) (B : C.ShortSpoke T g k b s j)
    (X : C.NoBasicOff S f) (Y : C.NoBasicSpoke S) (hst : s ≠ t) : d ≠ b := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rintro rfl
  obtain ⟨q,p,c,rfl,rfl,rfl,_⟩ := named_contact B.triangle rfl
  have D := B.side_contact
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
  exact J.short_corner h hn B hc W (hout j B.book B.spoke)

theorem no_two_short (A : C.SideBase S f e a d r) (A' : C.SideBase S f m a' d' r')
    (B : C.ShortSpoke T g k b s j) (hst : s ≠ t)
    (ha : Retained t b s a r) (ha' : Retained t b s a' r')
    (hd : Apart d d') (hn : d ≠ b) (hn' : d' ≠ b) : False := by
  have hc := (J.short_target h A B ha.join hst ha.fixed).resolve_left hn
  have hc' := (J.short_target h A' B ha'.join hst ha'.fixed).resolve_left hn'
  exact Clashes.meet h.feasible B.off (.inl hc.flip) (.inl hc'.flip) hd

include hinj in
theorem L_short (A : C.PriorityL S f e r) (B : C.ShortSpoke T g k b s j) : s = t := by
  by_contra hst
  have X := A.empty
  have Y := NoBasicSpoke.of_partners h.feasible J.left X
    (fun _ ht => A.single_partner h J.left J.first ht)
  have P := J.fixed_room h (B.side_contact) X B.outer hst A.side A.diff
  obtain ⟨_,_,_,_,_,_,H,H',h₁,h₂,hd,_⟩ := P.pair h hinj A.side A.diff A.options
  exact J.no_two_short h H H' B hst h₁ h₂ hd (J.short_input_ne h H B X Y hst)
    (J.short_input_ne h H' B X Y hst)

include hinj in
theorem P_short (A : C.PriorityP S f) (B : C.ShortSpoke T g k b s j) : s = t := by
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
  exact J.no_two_short h R.left R.right B hst
    ⟨R.away,hne,R.left.no_spoke B.ordinary⟩ ⟨R.away,hne,R.right.no_spoke B.ordinary⟩
    (R.inputs h.feasible hinj) (J.short_input_ne h R.left B X Y hst)
    (J.short_input_ne h R.right B X Y hst)

end PriorityJoin
end Tuza.ColorPlan

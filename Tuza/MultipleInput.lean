import Tuza.BaseGuardResults
import Tuza.OptionInput
import Tuza.RegularTips

/-! # The input equality exclusion for multiple additions (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem SideBase.high_cone (A : C.SideBase S f e s(x,α) d r) (hs : {S} ∈ F)
    (hr : r ∉ extended G F) (h2 : Two (C.BaseKey e))
    (he : s(x,y) ∈ S) (hz : z ∈ d)
    (hyz : s(y,z) ∈ G.edgeSet) (hout : s(y,z) ∉ extended G F) : False := by
  have W := (A.call.leg h.feasible (show x ∈ _ by simp) hz).1
  have hxy : G.Adj x y := triangle_subset_edges G
    ((h.feasible.valid _ hs).subset (mem_singleton_self _)) he
  have ht := triangle_mem G hxy hyz (W.adj h.feasible).symm
  rw [book_sides] at ht
  by_cases hh : e = s(x,y)
  · subst e
    obtain ⟨i,j,c,hd,ha,hr',_⟩ := named_contact A.triangle rfl
    have hne : x ≠ α := (show G.Adj x α from triangle_subset_edges G A.triangle
      (by simp : s(x,α) ∈ _)).ne
    have hya : y ≠ α := fun hh =>
      (A.contact.out h.feasible hs).1 (by rw [← hh]; exact he)
    have hxy' := hxy.ne
    rw [Sym2.eq_iff] at hd ha
    have hr'' : r = s(y,α) := by grind only
    rw [hr''] at hr A
    have hya' : G.Adj y α := triangle_subset_edges G A.triangle (by simp : s(y,α) ∈ _)
    have Z := (A.call.leg h.feasible (show α ∈ _ by simp) hz).1
    have H := triangle_mem G hya' (Z.adj h.feasible) (show G.Adj y z from hyz).symm
    rw [book_sides,pair_comm (s(y,z)),insert_comm] at H
    exact C.no_two_loose h Z.nonbase H (.inl ⟨hr,rfl⟩) (.inl ⟨hout,rfl⟩)
  exact C.two_base_no_spoke h hs A.edge he hh h2 ht
    (mem_sdiff.mpr ⟨(mem_sdiff.mp W.nonbase).1,W.off_ordinary_core⟩) (.inl hout)

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (hn : [u, v, w, x, y].Nodup)
    (B : C.SideContact (tri u w y) s(u, w) s(w, y) s(y, c) s(w, c))
    (hj : j ∈ books (F \ C.B)) (hsp : s(y,c) ∈ support j)
    (hs : s(w,c) ∉ extended G F) (hb : C.OrdinarySpoke s(y,c))
include h J hn B hj hsp hs hb

/-- The exceptional placement of the input gives a third insertion
uxy, using one spoke in each of two different books. -/
theorem high_corner (hc : c ≠ u ∧ c ≠ v ∧ c ≠ x)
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
      (singleton_subset_iff.mpr (C.single_ordinary J.right)),by simp [D]⟩,hp,?_,.inl hs,?_⟩
    · rw [scoreD]
      change ({W,X,tri u x y} : Finset _).card = 3 at hcard
      rw [hcard]
    intro z hz hz'
    have hnw := ne_of_mem_of_not_mem hz' J.outer
    simp only [D,W,X,biUnion_insert,singleton_biUnion,id_eq,occupied,mem_insert,
      mem_singleton,mem_union,support_singleton,book_sides] at hz ⊢
    grind only
  exact hoff ((A.spokes h hw hb).at_book h.feasible hj hsp).1

end PriorityJoin
end Tuza.ColorPlan

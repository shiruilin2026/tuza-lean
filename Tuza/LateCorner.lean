import Tuza.LateRoom
import Tuza.RegularTips

/-! # The spoke corner and the shared request input (§21)

The fixed spoke can be a requested input. In the outer placement
the two spokes from different books give a direct three-for-two
exchange without requiring a giant's other contacts. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    {u v w x y c z : V}
    (h : IsOptimal (triangles G) F)

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (hn : [u, v, w, x, y].Nodup)
    (B : C.SideContact (tri u w y) s(u, w) s(w, y) s(y, c) s(w, c))
include h J hn B

/-- The exceptional placement of the input gives a third insertion
uxy, using one spoke in each of two different books. -/
theorem late_corner (hb : C.OrdinarySpoke s(y, c)) (hs : s(w, c) ∉ extended G F)
    (hj : j ∈ books (F \ C.B)) (hby : s(y, c) ∈ support j)
    (hc : c ≠ u ∧ c ≠ v ∧ c ≠ x)
    (hw : C.OrdinarySpoke s(x, y)) (hoff : s(x, y) ∉ support j) : False := by
  obtain ⟨i, hi, hxy, _⟩ := id hw
  have hx : G.Adj u x := triangle_subset_edges G
    ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) (tip_edge _ _ _)
  have hy : G.Adj u y := triangle_subset_edges G
    ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) (tip_edge _ _ _)
  have hxy' : G.Adj x y := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 hxy
  have hY := triangle_mem G hx hxy' hy.symm
  have hD : c ≠ w ∧ c ≠ y := by
    have h₁ := (show G.Adj y c from triangle_subset_edges G B.triangle (by simp : s(y, c) ∈ _)).ne
    have h₂ := (show G.Adj w c from triangle_subset_edges G B.triangle (by simp : s(w, c) ∈ _)).ne
    exact ⟨h₂.symm, h₁.symm⟩
  let D : GroupFamily (Sym2 V) := {{tri u v x}, {tri u w y}}
  let W : Finset (Sym2 V) := {s(u, v), s(u, w), s(v, w)}
  let X : Finset (Sym2 V) := {s(w, y), s(y, c), s(w, c)}
  have hd := hn
  simp at hd
  have hxw : Disjoint W X := by
    simp only [W, X, disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
      Sym2.eq_iff]
    grind only
  have hyw : Disjoint W (tri u x y) := by
    simp only [W, book_sides, disjoint_insert_left, disjoint_singleton_left,
      mem_insert, mem_singleton,
      Sym2.eq_iff]
    grind only
  have hyx : Disjoint X (tri u x y) := by
    simp only [X, book_sides, disjoint_insert_left, disjoint_singleton_left,
      mem_insert, mem_singleton,
      Sym2.eq_iff]
    grind only
  obtain ⟨hp, hcard⟩ := three_disjoint J.contact B.triangle hY hxw hyw hyx
  have scoreD : score D = 6 := by
    have hsne : {tri u v x} ≠ ({tri u w y} : PageGroup _) := by
      intro he
      exact disjoint_left.mp (J.separate h.feasible) J.first (singleton_injective he ▸ J.first)
    simp [D, score, books, hsne]
  have A : C.MergedRequests D {W, X, tri u x y} s(x, y) s(y, c) s(w, c) := by
    refine ⟨⟨insert_subset (C.single_ordinary J.left)
      (singleton_subset_iff.mpr (C.single_ordinary J.right)), by simp [D]⟩, hp, ?_, .inl hs, ?_⟩
    · rw [scoreD]
      change ({W, X, tri u x y} : Finset _).card = 3 at hcard
      rw [hcard]
    intro z hz hz'
    have hnw := ne_of_mem_of_not_mem hz' J.outer
    simp only [D, W, X, biUnion_insert, singleton_biUnion, id_eq, occupied, mem_insert,
      mem_singleton, mem_union, support_singleton, book_sides] at hz ⊢
    grind only
  exact hoff ((A.spokes h hw hb).at_book h.feasible hj hby).1

end PriorityJoin

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (B : C.SideContact (tri u w y) s(u, w) k b s)
    (hn : [u, v, w, x, y].Nodup)
    (hs : s ∉ extended G F) (hst : s ≠ s(v, w))
    (hb : C.OrdinarySpoke b)
include h J B hn

include hb in
theorem input_inner (A : C.SideBase (tri u v x) s(u, v) s(u, x) a b r)
    (P : C.SideBase (tri u v x) s(u, v) s(u, x) p l t) : Retained s(v, w) b s p t := by
  refine ⟨P.inner_ne hn, ?_, P.no_spoke hb⟩
  rintro rfl
  obtain ⟨q, m, z, rfl, rfl, rfl, _⟩ := named_contact B.triangle rfl
  have hq := B.side
  simp only [OffPriority, Sym2.eq_iff] at hq
  have hqu : q ≠ u := fun hh => A.misses_single h.feasible J.left (by simp : q ∈ s(q, z))
    ⟨_, by simpa using J.first, by simp [hh]⟩
  have hz : z ≠ u ∧ z ≠ x := by
    have hx := A.misses_single h.feasible J.left (by simp : z ∈ s(q, z))
    exact ⟨fun hh => hx ⟨_, by simpa using J.first, by simp [hh]⟩,
      fun hh => hx ⟨_, by simpa using tip_edge u v x, by simp [hh]⟩⟩
  obtain ⟨i, j, c, heq, hp, ht, ht'⟩ := named_contact P.triangle rfl
  simp only [Sym2.eq_iff] at heq ht
  simp at hn
  have hm : m = u := by grind only
  subst m
  have hqy : q = y := by grind only
  subst q
  have hp' : p = s(x, z) := by rw [hp, Sym2.eq_iff]; grind only
  obtain ⟨o, hoe, hoa⟩ := common_vertex_in_triangle A.triangle
    (by simp : s(u, x) ∈ _) (by simp : a ∈ _)
  obtain ⟨W, _⟩ := A.call.leg h.feasible hoa (by simp : y ∈ s(y, z))
  obtain ⟨Z, _⟩ := A.call.leg h.feasible hoa (by simp : z ∈ s(y, z))
  have hou : o ≠ u := fun hh => W.off_single J.right (by rw [hh]; exact tip_edge u w y)
  obtain rfl := (Sym2.mem_iff.mp hoe).resolve_left hou
  exact P.no_spoke Z hp'

include hs hst hb in
theorem input_outer (X : C.OtherEmpty (tri u v x) s(u, v) s(v, x))
    (H : Two (C.BaseKey s(v, x)))
    (A : C.SideBase (tri u v x) s(u, v) s(v, x) a b r)
    (P : C.SideBase (tri u v x) s(u, v) s(v, x) p l t) : Retained s(v, w) b s p t := by
  obtain ⟨hpb, hts⟩ := J.outer_clear h B hn X hs hst P
  refine ⟨?_, hts, hpb⟩
  rintro rfl
  obtain ⟨q, m, z, rfl, rfl, rfl, _⟩ := named_contact B.triangle rfl
  have hc := J.outer_fixed_tip h B hn X hs hst (by simp : z ∈ s(q, z)) (by simp)
  have hk := B.side
  simp only [OffPriority, Sym2.eq_iff] at hk
  have hqu : q ≠ u := fun hh => A.misses_single h.feasible J.left (by simp : q ∈ s(q, z))
    ⟨_, by simpa using J.first, by simp [hh]⟩
  obtain ⟨o, hoe, hoa⟩ := common_vertex_in_triangle A.triangle
    (by simp : s(v, x) ∈ _) (by simp : a ∈ _)
  obtain ⟨W, hout⟩ := A.call.leg h.feasible hoa (by simp : q ∈ s(q, z))
  obtain ⟨Z, _⟩ := A.call.leg h.feasible hoa (by simp : z ∈ s(q, z))
  have hcross := triangle_subset_edges G J.contact (by simp : s(v, w) ∈ _)
  have hred := triangle_subset_edges G B.triangle (by simp : s(m, z) ∈ _)
  have hn' := hn
  simp at hn'
  by_cases hqw : q = w
  · subst q
    have hov : o ≠ v := fun hh => C.red_out h.feasible (r := s(v, w)) (.inl J.outer)
      (hh ▸ (mem_sdiff.mp W.nonbase).1)
    obtain rfl := (Sym2.mem_iff.mp hoe).resolve_left hov
    obtain ⟨i, j, c, heq, hp, ht, _⟩ := named_contact P.triangle rfl
    simp only [Sym2.eq_iff] at heq ht
    exact P.no_spoke W (by rw [hp, Sym2.eq_iff]; grind only)
  have hqy : q = y := by grind only
  subst q
  by_cases hmu : m = u
  · subst m
    have hou : o ≠ u := by rw [Sym2.mem_iff] at hoe; grind only
    have he := triangle_ends ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
      A.edge J.first hoe (by simp : u ∈ s(u, v)) hou
    have ho : s(v, x) ≠ s(o, u) := by rw [ne_eq, Sym2.eq_iff]; grind only
    have had := (show G.Adj o u from triangle_subset_edges G
      ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) he)
    apply C.two_base_no_spoke h J.left A.edge he ho H
      (g := s(o, z)) (r := s(u, z)) _ (mem_sdiff.mpr
        ⟨(mem_sdiff.mp Z.nonbase).1, Z.off_ordinary_core⟩) (.inl hs)
    rw [← book_sides]
    exact triangle_mem G had hred (Z.adj h.feasible).symm
  have hmw : m = w := by grind only
  subst m
  have hov : o ≠ v := by
    intro hh
    subst o
    have ht := triangle_mem G (show G.Adj v w from hcross) hred (Z.adj h.feasible).symm
    rw [book_sides, insert_comm] at ht
    exact C.no_two_loose h Z.nonbase ht (k := s(v, w)) (l := s(w, z))
      (.inl ⟨J.outer, rfl⟩) (.inl ⟨hs, rfl⟩)
  obtain rfl := (Sym2.mem_iff.mp hoe).resolve_left hov
  obtain ⟨j, hj, hy, _⟩ := id hb
  rw [Sym2.eq_swap (a := y) (b := w)] at B
  exact J.late_corner h hn B hb hs hj hy hc W (hout j hj hy)

end PriorityJoin
end Tuza.ColorPlan

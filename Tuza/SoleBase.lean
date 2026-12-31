import Tuza.OpposedTips
import Tuza.StrongLengths

/-! # A base is the only book contact at its regular single (§8.1) -/
namespace Tuza.ColorPlan.BookRows
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z d u v t : V} {i j : PageGroup (Sym2 V)} {e : Sym2 V}
    {T U : Finset (Sym2 V)} (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
include L h

/-- Record the actual contact triangle, including its full red edge. -/
theorem base_position (A : T ∈ C.baseTriangles s(x, z)) :
    ∃ u, T = tri x z u ∧ s(x, u) ∈ fixedEdges i ∧ C.Red s(z, u) ∧
      ∃ v, s(d, v) ∈ fixedEdges j := by
  obtain ⟨ht,f,e,r,⟨m,hm,hf,he⟩,hr,rfl⟩ := C.mem_baseTriangles.mp A
  obtain ⟨k,htr⟩ := C.tag_of_red hr
  have hk : C.BaseKey s(x, z) k := ⟨f,e,r,⟨m,hm,hf,he⟩,htr,hr,ht⟩
  obtain ⟨l,⟨w,hw,a,ha,hu⟩,hl⟩ := L.right.avoid k
  have hxy := (tri_distinct ((h.feasible.valid _ L.single).subset (mem_singleton_self _))).1
  have hne : s(x, z) ≠ s(y, z) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  obtain ⟨P,hp,hpn,hwp⟩ := C.base_loose_single h L.single (tip_edge _ _ _)
    (by simp [tri]) hne hk hw ha hu hl
  obtain ⟨β,α,u,hxz,rfl,rfl,hform⟩ := named_contact ht rfl
  have ht' : tri β α u ∈ triangles G := hform ▸ ht
  obtain ⟨hmi,hβ,_,_,hbase⟩ := C.base_rigid h L.single L.choice hxz.symm ht' hm hf he hr htr
    hp hpn hu rfl hwp ha hl.symm
  subst m β
  have hα : α = z := by rw [Sym2.eq_iff] at hxz; grind only
  subst α
  exact ⟨u,hform,hf,hr,hbase⟩

theorem base_unique (A : T ∈ C.baseTriangles s(x, z)) (B : U ∈ C.baseTriangles s(x, z)) :
    T = U := by
  obtain ⟨u,rfl,hu,_⟩ := L.base_position h A
  obtain ⟨v,rfl,hv,_⟩ := L.base_position h B
  obtain ⟨hi,hc⟩ := mem_filter.mp L.choice.left
  have hcard := (h.feasible.valid _ (mem_sdiff.mp hi).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hcard
  have heq := card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hu _ hv
  have huv : u = v := by rw [Sym2.eq_iff] at heq; grind only
  rw [huv]

private theorem no_loose_at_base (A : T ∈ C.baseTriangles s(x, z))
    (ht : s(x, t) ∈ support i) (hn : s(x, t) ∉ core (F \ C.B))
    (hadj : G.Adj z t) (hr : C.Red s(z, t)) : False := by
  have hT := (C.mem_baseTriangles.mp A).1
  obtain ⟨u,rfl,hb,hred,_⟩ := L.base_position h A
  have ho : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
  obtain ⟨hs,hc⟩ := ho.companion_spoke L.choice.left hb ht hn
  have hw : C.OrdinarySpoke s(u, t) := ⟨i,L.choice.left,hs,hc⟩
  have hut : G.Adj u t := ho.support_edge (mem_filter.mp L.choice.left).1 hs
  have hzu : G.Adj z u := triangle_subset_edges G (e := s(z, u)) hT (by simp [tri])
  obtain ⟨k,hk⟩ := C.tag_of_red hred
  obtain ⟨l,hl⟩ := C.tag_of_red hr
  have htri := triangle_mem G hut hadj.symm hzu
  rw [book_sides,Sym2.eq_swap (a := u) (b := z),Sym2.eq_swap (a := t) (b := z)] at htri
  exact C.no_two_loose h hw.nonbase htri hk hl

theorem base_no_left (A : T ∈ C.baseTriangles s(x, z)) (B : C.SpokeAt x z t) : False := by
  obtain ⟨_,_,_,hn⟩ := B.spoke
  exact L.no_loose_at_base h A (L.location h B).1 hn
    (triangle_subset_edges G (e := s(z, t)) B.triangle (by simp [tri])) B.red

theorem base_no_right (A : T ∈ C.baseTriangles s(x, z)) (B : C.SpokeAt y z t) : False := by
  obtain ⟨_,_,_,_,v,hv⟩ := L.base_position h A
  obtain rfl := L.swap.at_fixed_endpoint h B hv
  exact L.base_no_left h A (L.swap.also_right h B)

theorem sole_base (A : T ∈ C.baseTriangles s(x, z)) :
    (∀ U, C.BookContact s(x, z) U → U = T) ∧
    (∀ U, ¬ C.BookContact s(y, z) U) ∧ (∀ U, ¬ C.SpokeContact s(x, z) U) := by
  have hn : ∀ U, ¬ C.SpokeContact s(x, z) U := by
    intro U hU
    obtain ⟨_,_,B⟩ := (L.spoke_iff h).mp hU
    exact L.base_no_left h A B
  refine ⟨fun U hU => L.base_unique h (hU.resolve_right (hn U)) A,?_,hn⟩
  rintro U (hU|hU)
  · obtain ⟨k,hk⟩ := base_triangles_nonempty (show (C.baseTriangles s(x, z)).Nonempty from ⟨T,A⟩)
    obtain ⟨l,hl⟩ := base_triangles_nonempty (show (C.baseTriangles s(y, z)).Nonempty from ⟨U,hU⟩)
    obtain ⟨_,ha,hak⟩ := L.right.avoid k
    obtain ⟨_,hb,hbl⟩ := L.left.avoid l
    exact C.symmetric_loose h L.single L.choice ha hb hk hl hak hbl
  obtain ⟨_,_,B⟩ := (L.swap.spoke_iff h).mp hU
  exact L.base_no_right h A B

end Tuza.ColorPlan.BookRows

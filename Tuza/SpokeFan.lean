import Tuza.LengthSelection
import Tuza.OppositeGeometry

/-! # The paired spoke contacts of a fan (§10.1)

Only the two contacts with a shared exterior red are needed here.
There is no uniqueness assumption about other fans.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {a x y u : V} {e f r : Sym2 V} {P Q : PageGroup (Sym2 V)}

structure SpokeFan (C : ColorPlan G F) (a x y u : V) (P Q : PageGroup (Sym2 V)) : Prop where
  single : {tri a x y} ∈ F
  outer : s(a,u) ∉ extended G F
  first : P ∈ books (F \ C.B)
  second : Q ∈ books (F \ C.B)
  left : s(x,u) ∈ support P
  right : s(y,u) ∈ support Q
  offLeft : s(x,u) ∉ core (F \ C.B)
  offRight : s(y,u) ∉ core (F \ C.B)
  triLeft : tri a x u ∈ triangles G
  triRight : tri a y u ∈ triangles G

theorem FanLengths.spoke_fan (A : C.FanLengths a x y u)
    (h : IsOptimal (triangles G) F) (hs : {tri a x y} ∈ F)
    (hx : C.OrdinarySpoke s(x,u)) (hy : C.OrdinarySpoke s(y,u)) :
    ∃ P Q, C.SpokeFan a x y u P Q := by
  have wx := (A.first_tip u).mpr rfl
  have wy := (A.second_tip u).mpr rfl
  have hr := (C.fan_basic_keys h hs wx wy).1.1
  obtain ⟨_,ht⟩ := wx
  obtain ⟨_,hu⟩ := wy
  obtain ⟨P,hP,hxu,hn⟩ := hx
  obtain ⟨Q,hQ,hyu,hn'⟩ := hy
  exact ⟨P,Q,hs,hr,hP,hQ,hxu,hyu,hn,hn',ht.1,hu.1⟩

namespace SpokeFan
variable (A : C.SpokeFan a x y u P Q) (h : IsOptimal (triangles G) F)
include A

theorem flip : C.SpokeFan a y x u Q P :=
  ⟨by rw [tri_swap_last]; exact A.single,A.outer,A.second,A.first,A.right,A.left,
    A.offRight,A.offLeft,A.triRight,A.triLeft⟩

theorem spoke : C.OrdinarySpoke s(x,u) := ⟨_,A.first,A.left,A.offLeft⟩

theorem contact : {s(a,x),s(x,u),s(a,u)} ∈ triangles G := by
  rw [← tri_edges]
  exact A.triLeft

theorem distinct (hf : IsFeasible (triangles G) F) : [a,x,y,u].Nodup := by
  have h₁ := tri_distinct A.triLeft
  have h₂ := tri_distinct A.triRight
  have hxy := tri_distinct ((hf.valid _ A.single).subset (mem_singleton_self _))
  simp
  grind only

theorem red_misses : Apart s(a,u) s(x,y) := by
  have h₁ := tri_distinct A.triLeft
  have h₂ := tri_distinct A.triRight
  intro p hp hp'
  rw [Sym2.mem_iff] at hp hp'
  grind only

theorem red_ne (ht : {s(x,y),e,r} ∈ triangles G) :
    s(a,u) ≠ r := by
  rintro rfl
  obtain ⟨p,hp,hp'⟩ := common_vertex_in_triangle ht
    (by simp : s(a,u) ∈ _) (by simp : s(x,y) ∈ _)
  exact A.red_misses p hp hp'

theorem closure (hf : IsFeasible (triangles G) F) (he : s(y,u) ∈ support P) :
    s(x,y) ∈ closings G P := by
  have hS := (hf.valid _ A.single).subset (mem_singleton_self _)
  obtain ⟨hP,hc⟩ := mem_filter.mp A.first
  have hn : P ≠ {tri a x y} := by rintro rfl; simp at hc
  refine mem_closings.mpr ⟨triangle_subset_edges G hS (by simp [tri]),
    disjoint_right.mp (hf.disjoint (mem_sdiff.mp hP).1 A.single hn) (by simp [tri]),?_⟩
  intro p hp
  rcases Sym2.mem_iff.mp hp with rfl|rfl
  · exact ⟨_,A.left,by simp⟩
  exact ⟨_,he,by simp⟩

include h
theorem long_book (he : C.OrdinarySpoke e) (hr : r ∉ extended G F)
    (ht : {s(x,y),e,r} ∈ triangles G) : e ∈ support P := by
  have hn := A.distinct h.feasible
  simp at hn
  obtain ⟨H,ho,hsub,hu,hr',hd,_⟩ := C.expose_opposite h A.single (by simp [tri])
    (by simp [tri]) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    A.contact ht A.spoke.nonbase he.nonbase (.inl ⟨A.outer,rfl⟩) (.inl ⟨hr,rfl⟩) (A.red_ne ht)
  exact ho.same_spoke_book (triangles_triple G) (hsub (C.single_ordinary A.single))
    (by simp [tri]) (by simp [tri]) A.contact ht hd hu hr' (A.spoke.off_core ho.feasible hsub)
    (he.off_core ho.feasible hsub) (hsub (mem_filter.mp A.first).1) A.left

/-- A basic spoke on the long edge would put both its endpoints in the
same book, contradicting the exterior edge of the contact. -/
theorem no_long_spoke (he : C.OrdinarySpoke e) (hr : r ∉ extended G F)
    (ht : {s(x,y),e,r} ∈ triangles G) : False := by
  have heP := A.long_book h he hr ht
  have ht' : {s(y,x),e,r} ∈ triangles G := by rw [Sym2.eq_swap]; exact ht
  have heQ := A.flip.long_book h he hr ht'
  have heq := h.feasible.owner (mem_sdiff.mp (mem_filter.mp A.first).1).1
    (mem_sdiff.mp (mem_filter.mp A.second).1).1 heP heQ
  subst Q
  rcases C.spoke_position h.feasible A.single (by simp [tri]) ht (k := r)
      (.inl ⟨hr,rfl⟩) A.first heP with hh|hh
  · exact hh.2 ⟨_,A.right,by simp⟩
  exact hh.2 ⟨_,A.left,by simp⟩

/-- Lemma 10.1, first assertion. -/
theorem long_single (ht : T ∈ C.basicTriangles s(x,y)) : SinglePartner F (tri a x y) T := by
  obtain ⟨ht,e,he,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  have hiF := (mem_sdiff.mp hi).1
  rcases h.feasible.valid _ hiF with ⟨S,_,rfl⟩|⟨S,_,T,_,hn,_,rfl⟩
  · rw [support_singleton] at hei
    exact ⟨S,hiF,fun hS => C.tagged_partner_out h.feasible A.single (by simp [tri]) ht
      (a := r) (.inl ⟨hr,rfl⟩) (hS ▸ hei),not_disjoint_iff.mpr ⟨e,by simp,hei⟩⟩
  have hiB : ({S,T} : PageGroup _) ∈ books (F \ C.B) := mem_filter.mpr ⟨hi,card_pair hn⟩
  refine False.elim (A.no_long_spoke h ⟨_,hiB,hei,?_⟩ hr ht)
  intro hm
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hm
  obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ hej) hei
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨_,hiB,hej⟩)

end SpokeFan
end Tuza.ColorPlan

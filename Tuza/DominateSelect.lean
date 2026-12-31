import Tuza.GuardTrade

/-! # Choosing the last witness in Lemma 6.3

A class meets a single in at most one vertex. On the other demand of
the neighboring single, at most one of the two classes already used
can occur. This allows the witness to share a partner edge with any
of the three new triangles.
-/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {T R : Finset (Sym2 V)} {m w r k e t : Sym2 V} {x y z d u v : V}
    {P : PageGroup (Sym2 V)}

/-- A single can see a fixed class at only one vertex. -/
theorem tag_same_vertex (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (ht : {T} ∈ F) (hw : w ∈ T) (he : e ∈ T) (hr : C.Tag r k) (ht' : C.Tag t k)
    (huw : u ∈ w) (hur : u ∈ r) (hve : v ∈ e) (hvt : v ∈ t) : u = v := by
  by_contra hn
  have huv := triangle_ends ((h.valid _ ht).subset (mem_singleton_self T)) hw he huw hve hn
  have ho := IsFeasible.single_sub (C.single_ordinary ht) huv
  rcases C.equal_keys hr ht' with rfl | ⟨i,hi,hri,hti⟩
  · have heq : r = s(u,v) := Sym2.eq_of_ne_mem hn hur hvt (by simp) (by simp)
    exact C.tag_out h hr (heq.symm ▸ ho)
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hc := (C.closes i hi).1
  exact disjoint_left.mp (C.block_disjoint_ordinary h hi) ho
    ((h.valid _ hiF).block_pair hic hc (block_endpoint hc hri hur) (block_endpoint hc hti hvt) hn)

/-- A basic spoke witness and its common contact at a distinct
regular single, outside the exceptional case of Lemma 6.3. -/
structure Neighbor (C : ColorPlan G F) (x y z d : V) (P : PageGroup (Sym2 V))
    (T : Finset (Sym2 V)) (m : Sym2 V) (R : Finset (Sym2 V)) (w r k : Sym2 V) : Prop where
  single : {tri x y z} ∈ F
  regular : C.Regular T m R
  sep : tri x y z ≠ T
  witness : tri x z d ∈ triangles G
  exterior : s(z,d) ∉ extended G F
  book : P ∈ books (F \ C.B)
  partner : s(x,d) ∈ support P
  spoke : s(x,d) ∉ core (F \ C.B)
  demand : w ∈ T
  contact : {s(y,z),w,r} ∈ triangles G
  tag : C.Tag r k
  exception : s(y,d) ∉ T

namespace Neighbor
variable (J : C.Neighbor x y z d P T m R w r k)
include J

theorem separate (h : IsFeasible (triangles G) F) : Disjoint (tri x y z) T := by
  simpa using (show Disjoint (support {tri x y z}) (support {T}) from
    h.disjoint J.single J.regular.single (by simpa using J.sep))

theorem demand_ne (h : IsFeasible (triangles G) F) : w ≠ m := by
  intro heq
  apply J.regular.clear k
  rw [← heq]
  exact ⟨_,C.single_nonbase h J.single (by simp [tri] : s(y,z) ∈ tri x y z),r,J.tag,
    by rw [insert_comm]; exact J.contact⟩

theorem other (h : IsFeasible (triangles G) F) : ∃ e ∈ T, e ≠ w ∧ e ≠ m := by
  have hT := (h.valid _ J.regular.single).subset (mem_singleton_self T)
  have hsub : ({w,m} : Finset _) ⊆ T :=
    insert_subset J.demand (singleton_subset_iff.mpr J.regular.unused)
  have hc : (T \ {w,m}).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_pair (J.demand_ne h),triangles_triple _ _ hT]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T \ {w,m}).card by omega)
  exact ⟨e,(mem_sdiff.mp he).1,by simpa using (mem_sdiff.mp he).2⟩

/-- Neither endpoint of the original spoke can occur at the neighboring single. -/
theorem outside (h : IsFeasible (triangles G) F) (he : e ∈ T) : x ∉ e ∧ d ∉ e := by
  have hS := (h.valid _ J.single).subset (mem_singleton_self _)
  have hT := (h.valid _ J.regular.single).subset (mem_singleton_self T)
  have hsep := disjoint_left.mp (J.separate h)
  obtain ⟨hxy,_,hzx⟩ := tri_distinct hS
  have hdy : y ≠ d := by
    intro heq
    apply J.spoke
    exact mem_biUnion.mpr ⟨_,C.single_ordinary J.single,by simp [← heq,tri]⟩
  have hdz := (tri_distinct J.witness).2.1
  obtain ⟨v,hv,hvw⟩ := common_vertex_in_triangle J.contact
    (mem_insert_self _ _) (by simp : w ∈ ({s(y,z),w,r} : Finset _))
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨fun hx => hsep (by simp [tri] : s(x,_) ∈ tri x _ z)
        (triangle_ends hT he J.demand hx hvw hxy),
      fun hd => J.exception (triangle_ends hT J.demand he hvw hd hdy)⟩
  · refine ⟨fun hx => hsep (tip_edge _ _ _) (triangle_ends hT he J.demand hx hvw hzx.symm),?_⟩
    exact fun hd => J.exterior (mem_union_left _ (IsFeasible.single_sub J.regular.single
      (triangle_ends hT J.demand he hvw hd hdz)))

/-- The common contact has a vertex on the tag and on the other
single, distinct from both endpoints of the first demand. -/
theorem tip : ∃ u ∈ w, u ∈ r ∧ u ∉ s(y,z) := by
  obtain ⟨a,b,c,hab,hw,hr,hform⟩ := named_contact J.contact rfl
  obtain ⟨_,hbc,hca⟩ := tri_distinct (hform ▸ J.contact : tri a b c ∈ triangles G)
  exact ⟨c,by simp [hw],by simp [hr],by simp [hab,hca,hbc.symm]⟩

theorem key_ne (h : IsFeasible (triangles G) F) : k ≠ s(z,d) := by
  intro heq
  have htag : C.Tag s(z,d) k := .inl ⟨J.exterior,heq.symm⟩
  rcases C.equal_keys J.tag htag with hrd | ⟨i,hi,_,hd⟩
  · obtain ⟨u,huw,hur,hun⟩ := J.tip
    rw [hrd] at hur
    rcases Sym2.mem_iff.mp hur with rfl | rfl
    · exact hun (by simp)
    · exact (J.outside h J.demand).2 huw
  exact J.exterior (C.block_subset_extended hi hd)

/-- The other demand cannot see both the class of the common contact
and the exterior edge of the basic witness. -/
theorem incompatible (h : IsFeasible (triangles G) F)
    (he : e ∈ T) (hew : e ≠ w) (hk : C.LooseKey e k) (hd : C.LooseKey e s(z,d)) : False := by
  obtain ⟨u,huw,hur,hun⟩ := J.tip
  have hue : u ∈ e := by
    obtain ⟨g,_,s,hs,hZ⟩ := hk
    obtain ⟨v,hve,hvs⟩ := common_vertex_in_triangle hZ
      (mem_insert_self _ _) (by simp : s ∈ ({e,g,s} : Finset _))
    exact (C.tag_same_vertex h J.regular.single J.demand he J.tag hs huw hur hve hvs).symm ▸ hve
  have hze : z ∈ e := by
    obtain ⟨g,_,s,hs,hZ⟩ := hd
    have ht : C.Tag s(z,d) s(z,d) := .inl ⟨J.exterior,rfl⟩
    rcases C.equal_keys hs ht with hs' | ⟨i,hi,_,hd⟩
    · obtain ⟨v,hve,hvs⟩ := common_vertex_in_triangle hZ
        (mem_insert_self _ _) (by simp : s ∈ ({e,g,s} : Finset _))
      rw [hs'] at hvs
      rcases Sym2.mem_iff.mp hvs with rfl|rfl
      · exact hve
      · exact False.elim ((J.outside h he).2 hve)
    exact False.elim (J.exterior (C.block_subset_extended hi hd))
  have hzu : z ≠ u := by rintro rfl; exact hun (by simp)
  have eq : e = s(z,u) := Sym2.eq_of_ne_mem hzu hze hue (by simp) (by simp)
  have hm := triangle_ends J.contact (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    (by simp) huw hzu
  rw [← eq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|hw|hr
  · exact disjoint_left.mp (J.separate h) (by simp [tri]) he
  · exact hew hw
  · exact C.tag_out h J.tag (IsFeasible.single_sub (C.single_ordinary J.regular.single) (hr ▸ he))

theorem select (h : IsFeasible (triangles G) F) :
    ∃ e ∈ T, e ≠ w ∧ e ≠ m ∧ ∃ l, C.LooseKey e l ∧ l ≠ k ∧ l ≠ s(z,d) := by
  obtain ⟨e,he,hew,hem⟩ := J.other h
  refine ⟨e,he,hew,hem,?_⟩
  have L := J.regular.lists e he hem
  by_cases hk : C.LooseKey e k
  · obtain ⟨l,hl,hn⟩ := L.avoid k
    exact ⟨l,hl,hn,fun hd => J.incompatible h he hew hk (hd ▸ hl)⟩
  obtain ⟨l,hl,hn⟩ := L.avoid s(z,d)
  exact ⟨l,hl,fun hkl => hk (hkl ▸ hl),hn⟩

end Neighbor
end Tuza.ColorPlan

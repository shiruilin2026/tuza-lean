import Tuza.InputEdge

/-!
# Ordinary edges between the ends of a shared contact (§3.2)

The ordinary support contains each cross edge joining the red endpoint
at one single to the third vertex of the other single, whenever that
edge exists. Consequently the cross edges are neither red nor in a block.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {S T A W : Finset (Sym2 V)}
  {e f r a q k : Sym2 V} {x y z : V} {i : PageGroup (Sym2 V)}

theorem triangle_common_order (ht : W ∈ triangles G)
    (he : e ∈ W) (hf : f ∈ W) (hne : e ≠ f) :
    ∃ u v w : V, W = tri u v w ∧ e = s(u, v) ∧ f = s(u, w) := by
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  induction e using Sym2.ind with | h u v =>
  obtain ⟨w,hw⟩ := page_form he
  rw [hw] at hf ⊢
  simp only [tri,mem_insert,mem_singleton] at hf
  rcases hf with h | h | h
  · exact False.elim (hne h.symm)
  · exact ⟨v,u,w,tri_swap _ _ _,Sym2.eq_swap,h⟩
  · exact ⟨u,v,w,rfl,rfl,h.trans Sym2.eq_swap⟩

theorem triangle_ends {b c : V} (ht : A ∈ triangles G)
    (ha : a ∈ A) (he : e ∈ A) (hb : b ∈ a) (hc : c ∈ e) (hne : b ≠ c) :
    s(b, c) ∈ A := by
  obtain ⟨u,v,w,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  exact edge_of_endpoints (endpoint_of_tri ha hb) (endpoint_of_tri he hc) hne

theorem ValidGroup.block_pair (h : ValidGroup (triangles G) i) (hc : i.card = 2)
    (hk : k ∈ closings G i) (hx : OnGroup i x) (hy : OnGroup i y) (hne : x ≠ y) :
    s(x, y) ∈ insert k (support i) := by
  obtain ⟨a,b,c,d,rfl,_,_⟩ := h.shape hc
  obtain rfl := mem_singleton.mp (closing_subset G a b c d hk)
  rw [on_pair] at hx hy
  rw [mem_insert,Sym2.eq_iff,support_pair,mem_union]
  have h₁ := @edge_of_endpoints V _ a b c x y
  have h₂ := @edge_of_endpoints V _ a b d x y
  grind only

namespace ColorPlan

variable {C : ColorPlan G F}

theorem Incidence.demand_mem (ha : C.Incidence S A a q) : a ∈ A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := ha
  exact mem_insert_self _ _

theorem Incidence.key_of_unoccupied (ha : C.Incidence S A a q) (he : e ∈ A)
    (ho : e ∉ occupied (F \ C.B)) : C.Red e ∧ C.Tag e q := by
  obtain ⟨_,_,_,hab,b,hb,d,hd,htag,rfl⟩ := ha
  rw [mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact False.elim (ho (mem_sdiff.mp hab).1)
  · exact False.elim (ho (mem_sdiff.mp hb).1)
  · exact ⟨hd,htag⟩

theorem Incidence.key_of_red (ha : C.Incidence S A a q)
    (h : IsFeasible (triangles G) F) (he : e ∈ A) (hr : C.Red e) :
    C.Tag e q := (ha.key_of_unoccupied he (C.red_out h hr)).2

/-- If two known occupied edges occur in an incidence, the remaining
edge is red and has the prescribed key. -/
theorem Incidence.red_third (ha : C.Incidence S A a q)
    (h : IsFeasible (triangles G) F) (he : e ∈ occupied (F \ C.B))
    (hf : f ∈ occupied (F \ C.B)) (heq : A = {e,f,r}) : C.Red r ∧ C.Tag r q := by
  obtain ⟨_,_,_,_,b,_,d,hd,htag,ha'⟩ := ha
  have hmem : d ∈ A := by simp [ha']
  rw [heq,mem_insert,mem_insert,mem_singleton] at hmem
  have hdo := C.red_out h hd
  rcases hmem with rfl | rfl | rfl
  · exact False.elim (hdo he)
  · exact False.elim (hdo hf)
  · exact ⟨hd,htag⟩

variable (C)

theorem block_disjoint_ordinary (h : IsFeasible (triangles G) F) (hi : i ∈ C.B) :
    Disjoint (occupied (F \ C.B)) (insert (C.extra i) (support i)) :=
  (disjoint_biUnion_left _ _ _).mpr fun _ hg => C.rest_disjoint h hg hi

theorem ordinary_cross (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (hs' : s(y, z) ∈ S) (hxy : s(x, y) ∈ G.edgeSet) (hr : C.Red s(x, y))
    (hxz : s(x, z) ∈ G.edgeSet) : s(x, z) ∈ occupied (F \ C.B) := by
  have hyz := triangle_subset_edges G
    ((h.feasible.valid _ hs).subset (mem_singleton_self S)) hs'
  have ht := triangle_mem G hxy hyz (show G.Adj x z from hxz).symm
  have hnf : C.Nonface (tri x y z) := by
    intro i hi hsub
    exact disjoint_left.mp (C.rest_disjoint h.feasible (C.single_ordinary hs) hi)
      (by simpa using hs') (hsub (by simp [tri]))
  obtain ⟨L,ho,hsub,hback,_⟩ := C.orient_nonface h ht hnf
  have h2 := ho.single_two (triangles_triple G) (hsub (C.single_ordinary hs))
    hs' ht (by simp [tri])
  by_contra hno
  have hle : tri x y z ∩ occupied L ⊆ {s(y, z)} := by
    intro a ha
    obtain ⟨hat,hao⟩ := mem_inter.mp ha
    have hm := hback a hat hao
    rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hat
    rcases hat with rfl | rfl | rfl
    · exact False.elim (C.red_out h.feasible hr hm)
    · exact mem_singleton_self _
    · contradiction
  have := card_le_card hle
  rw [card_singleton] at this
  exact (by decide : ¬ 2 ≤ 1) (h2.trans this)

/-- Equal keys mean an identical edge or a common block. -/
theorem equal_keys {r' : Sym2 V} (hr : C.Tag r q) (hr' : C.Tag r' q) :
    r = r' ∨ ∃ i ∈ C.B, r ∈ insert (C.extra i) (support i) ∧
      r' ∈ insert (C.extra i) (support i) := by
  rcases hr with ⟨hn,rfl⟩ | ⟨g,hg,rfl,hg'⟩
  · rcases hr' with ⟨_,heq⟩ | ⟨g,hg,heq,_⟩
    · exact .inl heq.symm
    · exact False.elim (hn (by rw [heq]; exact C.block_subset_extended hg (mem_insert_self _ _)))
  · rcases hr' with ⟨hn,heq⟩ | ⟨j,hj,heq,hj'⟩
    · exact False.elim (hn (heq.symm ▸ C.block_subset_extended hg (mem_insert_self _ _)))
    · obtain rfl := C.injective hg hj heq
      exact .inr ⟨g,hg,hg',hj'⟩

end ColorPlan
end Tuza

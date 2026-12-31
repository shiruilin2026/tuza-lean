import Tuza.ConflictEdges

/-!
# Conflict geometry at two singles (§3.2)

With the two candidate demands written as ax and by, their ends a and b
belong to the shared contact. Unless both are the common vertex u, a
shared edge must be xy, and a shared block must contain xy.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T A Y W : Finset (Sym2 V)} {u v w x y a b : V}
  {k q l e : Sym2 V} {i : PageGroup (Sym2 V)}

structure Joined (C : ColorPlan G F) (S T W : Finset (Sym2 V)) (u v w x y : V)
    (k : Sym2 V) : Prop where
  left : {S} ∈ F
  right : {T} ∈ F
  ne : S ≠ T
  s : S = tri u v x
  t : T = tri u w y
  contact : W = tri u v w
  triangle : W ∈ triangles G
  red : C.Red s(v, w)
  tag : C.Tag s(v, w) k

namespace Joined

variable (J : C.Joined S T W u v w x y k)
include J

theorem flip : C.Joined T S W u w v y x k :=
  ⟨J.right,J.left,J.ne.symm,J.t,J.s,J.contact.trans (tri_swap_last _ _ _),J.triangle,
    by rw [Sym2.eq_swap]; exact J.red,by rw [Sym2.eq_swap]; exact J.tag⟩

theorem separated (h : IsFeasible (triangles G) F) : Disjoint S T := by
  simpa using (show Disjoint (support {S}) (support {T}) from
    h.disjoint J.left J.right (by simpa using J.ne))

theorem outside (h : IsFeasible (triangles G) F) : u ≠ y ∧ v ≠ y ∧ x ≠ y := by
  have hs := J.separated h
  have ht := (h.valid _ J.right).subset (mem_singleton_self T)
  rw [J.t] at ht
  have hy : s(u, y) ∉ S := disjoint_right.mp hs (by rw [J.t]; exact tip_edge _ _ _)
  rw [J.s] at hy
  exact ⟨(tri_distinct ht).2.2.symm,fun he => hy (by rw [← he]; simp [tri]),
    fun he => hy (by rw [← he]; exact tip_edge _ _ _)⟩

/-- Neither uy nor vy, when present, can be a loose edge. -/
theorem cross (h : IsOptimal (triangles G) F) (ha : a = u ∨ a = v) :
    a ≠ y ∧ (s(a, y) ∈ G.edgeSet → s(a, y) ∈ occupied (F \ C.B)) := by
  obtain ⟨huy,hvy,_⟩ := J.outside h.feasible
  rcases ha with rfl | rfl
  · exact ⟨huy,fun _ => IsFeasible.single_sub (C.single_ordinary J.right)
      (by rw [J.t]; exact tip_edge _ _ _)⟩
  · exact ⟨hvy,C.ordinary_cross h J.right (by rw [J.t]; simp [tri] : s(w, y) ∈ T)
      (triangle_subset_edges G J.triangle (by rw [J.contact]; simp [tri])) J.red⟩

theorem common_block_at_contact (h : IsOptimal (triangles G) F)
    (hi : i ∈ C.B) (hk : k ≠ C.extra i)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = w ∨ b = y)
    (ha' : OnGroup i a) (hb' : OnGroup i b) : a = u ∧ b = u := by
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hvi := h.feasible.valid i hiF
  have hp (hn : a ≠ b) := hvi.block_pair hic (C.closes _ hi).1 ha' hb' hn
  have hover (hn : a ≠ b) (hm : s(a, b) ∈ occupied (F \ C.B)) : False :=
    disjoint_left.mp (C.block_disjoint_ordinary h.feasible hi) hm (hp hn)
  obtain ⟨huv,hvw,hwu⟩ := tri_distinct (show tri u v w ∈ triangles G by
    rw [← J.contact]; exact J.triangle)
  rcases hb with rfl | rfl | rfl
  · rcases ha with rfl | rfl
    · exact ⟨rfl,rfl⟩
    exact False.elim (hover huv.symm (IsFeasible.single_sub (C.single_ordinary J.left)
      (by rw [J.s,Sym2.eq_swap]; simp [tri])))
  · rcases ha with rfl | rfl
    · exact False.elim (hover hwu.symm (IsFeasible.single_sub (C.single_ordinary J.right)
        (by rw [J.t]; simp [tri])))
    exact False.elim (hk (C.tag_block h.feasible hi (hp hvw) J.tag))
  · obtain ⟨hn,ho⟩ := J.cross h ha
    exact False.elim (hover hn (ho (hvi.block_edge (C.closes _ hi).1 (hp hn))))

/-- In a common block outside the class of W, the only alternative to
the pair of demands through u is a block containing both x and y. -/
theorem shared_block (h : IsOptimal (triangles G) F) (hi : i ∈ C.B)
    (hk : k ≠ C.extra i) (ha : a = u ∨ a = v) (hb : b = u ∨ b = w) (hne : a ≠ b)
    (ha' : ∃ z ∈ s(a, x), OnGroup i z) (hb' : ∃ z ∈ s(b, y), OnGroup i z) :
    s(x, y) ∈ insert (C.extra i) (support i) := by
  obtain ⟨z,hz,hzi⟩ := ha'
  obtain ⟨z',hz',hzi'⟩ := hb'
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · have hz' := Sym2.mem_iff.mp hz'
    have hh := J.common_block_at_contact h hi hk ha (b := z') (by grind only) hzi hzi'
    have huy := (J.outside h.feasible).1
    grind only
  rcases Sym2.mem_iff.mp hz' with rfl | rfl
  · have hh := J.flip.common_block_at_contact h hi hk hb (Or.inr (Or.inr rfl)) hzi' hzi
    have hux := (J.flip.outside h.feasible).1
    grind only
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  exact (h.feasible.valid _ hiF).block_pair hic (C.closes _ hi).1 hzi hzi'
    (J.outside h.feasible).2.2

theorem cross_key (h : IsOptimal (triangles G) F) (ha : a = u ∨ a = v)
    (hA : C.Incidence S A s(a, x) q) (hxy : s(x, y) ∈ A) :
    C.Red s(x, y) ∧ C.Tag s(x, y) q := by
  obtain ⟨hay,ho⟩ := J.cross h ha
  have hax := hA.demand_mem
  have hay' := triangle_ends hA.1 hax hxy (by simp : a ∈ s(a, x))
    (by simp : y ∈ s(x, y)) hay
  have hform : A = tri a x y := by
    obtain ⟨l,m,n,_,_,_,heq⟩ := (mem_triangles G).mp hA.1
    rw [heq] at hax
    obtain ⟨d,hd⟩ := page_form hax
    have hek := heq.trans hd
    have hy := endpoint_of_tri (hek ▸ hxy : s(x, y) ∈ tri a x d) (by simp : y ∈ s(x, y))
    have hne := (J.outside h.feasible).2.2
    have he : y = d := by grind only
    rwa [he]
  exact hA.red_third h.feasible (mem_sdiff.mp hA.2.2.2.1).1
    (ho (triangle_subset_edges G hA.1 hay')) (hform.trans (book_sides _ _ _))

theorem share_edge (h : IsOptimal (triangles G) F)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = w) (hne : a ≠ b)
    (hA : C.Incidence S A s(a, x) q) (hY : C.Incidence T Y s(b, y) l)
    (hAW : Disjoint A W) (hYW : Disjoint Y W) (heA : e ∈ A) (heY : e ∈ Y) :
    e = s(x, y) ∧ C.Red e ∧ C.Tag e q ∧ C.Tag e l := by
  have hab : s(a, b) ∈ W := by
    rw [J.contact]
    exact edge_of_endpoints (by grind only) (by grind only) hne
  obtain ⟨z,hz,hze⟩ := common_vertex_in_triangle hA.1 hA.demand_mem heA
  obtain ⟨t,ht,hte⟩ := common_vertex_in_triangle hY.1 hY.demand_mem heY
  have hz' : z = x := by
    refine (Sym2.mem_iff.mp hz).resolve_left ?_
    intro heq
    exact disjoint_right.mp hYW hab (triangle_ends hY.1 heY hY.demand_mem
      (heq ▸ hze) (by simp) hne)
  have ht' : t = y := by
    refine (Sym2.mem_iff.mp ht).resolve_left ?_
    intro heq
    exact disjoint_right.mp hAW hab (triangle_ends hA.1 hA.demand_mem heA
      (by simp) (heq ▸ hte) hne)
  obtain rfl := (Sym2.mem_and_mem_iff (J.outside h.feasible).2.2).mp
    (show x ∈ e ∧ y ∈ e from ⟨hz' ▸ hze,ht' ▸ hte⟩)
  obtain ⟨hr,hq⟩ := J.cross_key h ha hA heA
  exact ⟨rfl,hr,hq,hY.key_of_red h.feasible heY hr⟩

end Joined
end Tuza.ColorPlan

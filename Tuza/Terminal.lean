import Tuza.OmittedSet

/-!
# The six vertices of three simultaneous omissions (§5)

The opposite terminal and extra cannot form a loose edge. The graph
edge condition is explicit because the exterior clause of `Tag` applies
to every pair outside the extended support, including nonedges.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E S T : Finset (Sym2 V)} {e f r k : Sym2 V} {a b c x y z : V}

structure ThreeFrame (C : ColorPlan G F) (E : Finset (Sym2 V)) (a b c x y z : V) : Prop where
  abc : tri a b c ∈ triangles G
  abx : {tri a b x} ∈ F
  acy : {tri a c y} ∈ F
  bcz : {tri b c z} ∈ F
  ab : s(a, b) ∈ E
  ac : s(a, c) ∈ E
  bc : s(b, c) ∈ E
  nodup : [a,b,c,x,y,z].Nodup
  cx : s(c, x) ∈ G.edgeSet → ∀ k, ¬ C.Tag s(c, x) k
  byEdge : s(b, y) ∈ G.edgeSet → ∀ k, ¬ C.Tag s(b, y) k
  az : s(a, z) ∈ G.edgeSet → ∀ k, ¬ C.Tag s(a, z) k

namespace OmittedSet
variable (L : C.OmittedSet E) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (one : ∀ S, {S} ∈ F → (S ∩ E).card ≤ 1)

include L in
theorem single_through (hf : IsFeasible (triangles G) F) (hab : s(a, b) ∈ E) :
    ∃ x, {tri a b x} ∈ F := by
  obtain ⟨S,hs,he,_⟩ := L.eligible _ hab
  obtain ⟨p,q,r,_,_,_,rfl⟩ :=
    (mem_triangles G).mp ((hf.valid _ hs).subset (mem_singleton_self S))
  obtain ⟨x,hx⟩ := page_form he
  exact ⟨x,hx ▸ hs⟩

include L h hinj in
/-- A tagged edge paired with a single edge at an omission must be the
basic exterior red edge there. -/
theorem single_partner_key (he : e ∈ E) (hs : {S} ∈ F) (hf : f ∈ S)
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k) : C.BasicKey e k :=
  (C.eligible_basic h hinj (L.eligible _ he)
    (.inl ⟨f,C.single_nonbase h.feasible hs hf,r,hr,ht⟩)).1

include L h hinj in
/-- A loose opposite pair would give the same basic key to two
different omitted edges. -/
theorem no_opposite (hs : {tri a b x} ∈ F)
    (hac : s(a, c) ∈ E) (hbc : s(b, c) ∈ E)
    (hcx : s(c, x) ∈ G.edgeSet) (k : Sym2 V) : ¬ C.Tag s(c, x) k := by
  intro ht
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  have adj {u v : V} (he : s(u, v) ∈ E) : G.Adj u v := by
    obtain ⟨T,hT,het,_⟩ := L.eligible _ he
    exact triangle_subset_edges G ((h.feasible.valid _ hT).subset (mem_singleton_self _)) het
  have key {u : V} (huc : s(u, c) ∈ E) (hux : s(u, x) ∈ tri a b x) :
      C.BasicKey s(u, c) k := by
    have hux' : G.Adj u x := triangle_subset_edges G hS hux
    have hu := triangle_mem G (adj huc) hcx hux'.symm
    rw [book_sides] at hu
    exact L.single_partner_key h hinj huc hs hux hu ht
  have heq := L.unique _ hac _ hbc _
    (key hac (tip_edge _ _ _)) (key hbc (by simp [tri]))
  have hab := (tri_distinct hS).1
  rw [Sym2.eq_iff] at heq
  grind only

include one in
theorem separate (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (ht : {T} ∈ F)
    (he : e ∈ S) (hE : e ∈ E) (hf' : f ∈ T) (hF : f ∈ E) (hne : e ≠ f) :
    Disjoint S T := by
  have hn : {S} ≠ ({T} : PageGroup (Sym2 V)) := by
    intro hh
    obtain rfl := singleton_injective hh
    exact hne (card_le_one.mp (one _ hs) _ (mem_inter.mpr ⟨he,hE⟩) _
      (mem_inter.mpr ⟨hf',hF⟩))
  simpa only [Function.onFun,support_singleton] using hf.disjoint hs ht hn

include L h hinj one in
theorem three_frame (ht : tri a b c ∈ triangles G)
    (hab : s(a, b) ∈ E) (hac : s(a, c) ∈ E) (hbc : s(b, c) ∈ E) :
    ∃ x y z, C.ThreeFrame E a b c x y z := by
  obtain ⟨x,hx⟩ := L.single_through h.feasible hab
  obtain ⟨y,hy⟩ := L.single_through h.feasible hac
  obtain ⟨z,hz⟩ := L.single_through h.feasible hbc
  refine ⟨x,y,z,ht,hx,hy,hz,hab,hac,hbc,?_,L.no_opposite h hinj hx hac hbc,
    L.no_opposite h hinj hy hab (by rw [Sym2.eq_swap]; exact hbc),
    L.no_opposite h hinj hz (by rw [Sym2.eq_swap]; exact hab)
      (by rw [Sym2.eq_swap]; exact hac)⟩
  obtain ⟨hab',hbc',hca'⟩ := tri_distinct ht
  obtain ⟨_,hbx,hxa⟩ := tri_distinct ((h.feasible.valid _ hx).subset (mem_singleton_self _))
  obtain ⟨_,hcy,hya⟩ := tri_distinct ((h.feasible.valid _ hy).subset (mem_singleton_self _))
  obtain ⟨_,hcz,hzb⟩ := tri_distinct ((h.feasible.valid _ hz).subset (mem_singleton_self _))
  have dxy := separate one h.feasible hx hy (by simp [tri]) hab (by simp [tri]) hac
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
  have dxz := separate one h.feasible hx hz (by simp [tri]) hab (by simp [tri]) hbc
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
  have dyz := separate one h.feasible hy hz (by simp [tri]) hac (by simp [tri]) hbc
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
  have hxc : x ≠ c := fun hh => disjoint_left.mp dxy (tip_edge _ _ _) (by simp [hh,tri])
  have hyb : y ≠ b := fun hh => disjoint_right.mp dxy (tip_edge _ _ _) (by simp [hh,tri])
  have hza : z ≠ a := fun hh => disjoint_right.mp dxz (tip_edge _ _ _) (by
    rw [hh,Sym2.eq_swap]; simp [tri])
  have hxy : x ≠ y := fun hh => disjoint_left.mp dxy (tip_edge _ _ _)
    (by rw [hh]; exact tip_edge _ _ _)
  have hxz : x ≠ z := fun hh => disjoint_left.mp dxz (by simp [tri] : s(b,x) ∈ _)
    (by rw [hh]; exact tip_edge _ _ _)
  have hyz : y ≠ z := fun hh => disjoint_left.mp dyz (by simp [tri] : s(c,y) ∈ _)
    (by simp [hh,tri])
  simp
  grind only

end OmittedSet
end Tuza.ColorPlan

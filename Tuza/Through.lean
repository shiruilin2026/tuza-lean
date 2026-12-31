import Tuza.Conflict

/-!
# The pair of candidates through the common vertex (§3.2)

We only require that the partners are ordinary book edges. The geometry
also applies when the partners are spokes. No information about their
input targets is needed.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T A Y W : Finset (Sym2 V)} {u v w x y a b : V}
  {k q l e f g r r' : Sym2 V} {i : PageGroup (Sym2 V)}

/-- Two distinct edges of a triangle contain every vertex of it. -/
theorem triangle_two_edges (ht : A ∈ triangles G)
    (he : e ∈ A) (hu : u ∈ e) (hf : f ∈ A) (hg : g ∈ A) (hne : f ≠ g) :
    u ∈ f ∨ u ∈ g := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  have h := endpoint_of_tri he hu
  simp only [tri,mem_insert,mem_singleton] at hf hg
  rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;>
    simp only [Sym2.mem_iff] <;> grind only

private theorem edge_other_end (ht : A ∈ triangles G) (he : e ∈ A) (hu : u ∈ e) :
    ∃ d, d ≠ u ∧ e = s(u, d) := by
  induction e using Sym2.ind with | h a b =>
  have hn := (show G.Adj a b from triangle_subset_edges G ht he).ne
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨b,hn.symm,rfl⟩
  · exact ⟨a,hn,Sym2.eq_swap⟩

namespace ColorPlan

theorem book_not_single (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hf : f ∈ occupied (books (F \ C.B))) : f ∉ S := by
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hf
  obtain ⟨hi',hic⟩ := mem_filter.mp hi
  have hn : i ≠ {S} := by rintro rfl; simp at hic
  intro hm
  exact disjoint_left.mp (h.disjoint (mem_sdiff.mp hi').1 hs hn) hfi (by simpa using hm)

/-- Identify the partner from membership in an ordinary book. -/
theorem Incidence.book_edge (hA : C.Incidence S A e q)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B))) :
    ∃ r, C.Red r ∧ C.Tag r q ∧ A = {e,f,r} := by
  obtain ⟨_,_,hes,_,a,_,r,hr,htag,rfl⟩ := hA
  have hfo := occupied_mono (show books (F \ C.B) ⊆ F \ C.B from filter_subset _ _) hfb
  rw [mem_insert,mem_insert,mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact False.elim (book_not_single h hs hfb hes)
  · exact ⟨r,hr,htag,rfl⟩
  · exact False.elim (C.red_out h hr hfo)

theorem Incidence.book_avoids (hA : C.Incidence S A e q)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (ht : {T} ∈ F)
    (hne : S ≠ T) (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B))) :
    Disjoint A T := by
  have hst : Disjoint S T := by
    simpa using (show Disjoint (support {S}) (support {T}) from
      h.disjoint hs ht (by simpa using hne))
  obtain ⟨d,hr,_,heq⟩ := hA.book_edge h hs hf hfb
  refine disjoint_left.mpr fun a ha hat => ?_
  rw [heq,mem_insert,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact disjoint_left.mp hst hA.2.2.1 hat
  · exact book_not_single h ht hfb hat
  · exact C.red_out h hr (IsFeasible.single_sub (C.single_ordinary ht) hat)

/-- If a block contains u, any edge of that block in a triangle on
the single edge ux must also contain u. -/
theorem Incidence.block_at (hA : C.Incidence S A s(u, x) q)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (hi : i ∈ C.B)
    (hu : OnGroup i u) (hr : r ∈ A) (hri : r ∈ insert (C.extra i) (support i)) : u ∈ r := by
  obtain ⟨v,hv,hvr⟩ := common_vertex_in_triangle hA.1 hA.demand_mem hr
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hvr
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hx := block_endpoint (C.closes i hi).1 hri hvr
  have he := triangle_subset_edges G hA.1 hA.demand_mem
  have hmem := (h.valid i hiF).block_contains hic (C.closes i hi).1 hu hx he
  exact False.elim (disjoint_left.mp (C.rest_disjoint h (C.single_ordinary hs) hi)
    (by simpa using hA.2.2.1) hmem)

namespace Joined

variable (J : C.Joined S T W u v w x y k)
include J

/-- A shared ordinary partner edge forces both demands through u and
the shared edge itself through u. This covers all four candidate pairs. -/
theorem shared_partner (h : IsOptimal (triangles G) F)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = w)
    (hA : C.Incidence S A s(a, x) q) (hY : C.Incidence T Y s(b, y) l)
    (hAW : Disjoint A W) (hYW : Disjoint Y W)
    (he : e ∈ occupied (F \ C.B)) (heA : e ∈ A) (heY : e ∈ Y) :
    a = u ∧ b = u ∧ u ∈ e := by
  have hab : a = b := by
    by_contra hn
    exact C.red_out h.feasible (J.share_edge h ha hb hn hA hY hAW hYW heA heY).2.1 he
  have hvw := (tri_distinct (show tri u v w ∈ triangles G by
    rw [← J.contact]; exact J.triangle)).2.1
  have hau : a = u := by grind only
  have hbu := hab.symm.trans hau
  refine ⟨hau,hbu,?_⟩
  by_contra hu
  obtain ⟨m,hm,hme⟩ := common_vertex_in_triangle hA.1 hA.demand_mem heA
  obtain ⟨n,hn,hne⟩ := common_vertex_in_triangle hY.1 hY.demand_mem heY
  have hx : m = x := (Sym2.mem_iff.mp hm).resolve_left (fun h' => hu (by rwa [← hau,← h']))
  have hy : n = y := (Sym2.mem_iff.mp hn).resolve_left (fun h' => hu (by rwa [← hbu,← h']))
  have heq := (Sym2.mem_and_mem_iff (J.outside h.feasible).2.2).mp
    (show x ∈ e ∧ y ∈ e from ⟨hx ▸ hme,hy ▸ hne⟩)
  subst e
  exact C.red_out h.feasible (J.cross_key h ha hA heA).1 he

/-- On ux paired with uy, a common edge cannot miss u. Otherwise y
lies on A and forces the single edge uy into A as well. -/
theorem shared_through (h : IsFeasible (triangles G) F)
    (hA : C.Incidence S A s(u, x) q) (hY : C.Incidence T Y s(u, y) l)
    (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B)))
    (heA : e ∈ A) (heY : e ∈ Y) : u ∈ e := by
  obtain ⟨z,hz,hze⟩ := common_vertex_in_triangle hY.1 hY.demand_mem heY
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hze
  have hat := hA.book_avoids h J.left J.right J.ne hf hfb
  have huy := triangle_ends hA.1 hA.demand_mem heA (by simp) hze (J.outside h).1
  exact False.elim (disjoint_left.mp hat huy (by rw [J.t]; exact tip_edge _ _ _))

theorem same_partner_through (h : IsFeasible (triangles G) F)
    (hA : C.Incidence S A s(u, x) q) (hY : C.Incidence T Y s(u, y) l)
    (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B))) (hg : g ∈ Y) (heq : f = g) :
    u ∈ f :=
  J.shared_through h hA hY hf hfb hf (heq ▸ hg)

/-- The other endpoint of a common edge belongs to both partners. -/
theorem shared_tip (h : IsFeasible (triangles G) F)
    (hA : C.Incidence S A s(u, x) q) (hY : C.Incidence T Y s(u, y) l)
    (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B)))
    (hg : g ∈ Y) (hgb : g ∈ occupied (books (F \ C.B)))
    (heA : e ∈ A) (heY : e ∈ Y) : ∃ d ∈ f, d ∈ g ∧ e = s(u, d) := by
  have hu := J.shared_through h hA hY hf hfb heA heY
  obtain ⟨d,hdu,rfl⟩ := edge_other_end hA.1 heA hu
  have hat := hA.book_avoids h J.left J.right J.ne hf hfb
  have hys := hY.book_avoids h J.right J.left J.ne.symm hg hgb
  have hdx : d ≠ x := by
    rintro rfl
    exact disjoint_left.mp hys heY (by rw [J.s]; exact tip_edge _ _ _)
  have hdy : d ≠ y := by
    rintro rfl
    exact disjoint_left.mp hat heA (by rw [J.t]; exact tip_edge _ _ _)
  have hfn : f ≠ s(u, x) := fun hh => book_not_single h J.left hfb (hh ▸ hA.2.2.1)
  have hgn : g ≠ s(u, y) := fun hh => book_not_single h J.right hgb (hh ▸ hY.2.2.1)
  refine ⟨d,?_,?_,rfl⟩
  · exact (triangle_two_edges hA.1 heA (by simp) hf hA.demand_mem hfn).resolve_right
      (by simp [hdu,hdx])
  · exact (triangle_two_edges hY.1 heY (by simp) hg hY.demand_mem hgn).resolve_right
      (by simp [hdu,hdy])

theorem disjoint_of_partners (h : IsFeasible (triangles G) F)
    (hA : C.Incidence S A s(u, x) q) (hY : C.Incidence T Y s(u, y) l)
    (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B)))
    (hg : g ∈ Y) (hgb : g ∈ occupied (books (F \ C.B)))
    (hfg : ∀ z ∈ f, z ∉ g) : Disjoint A Y := by
  refine disjoint_left.mpr fun e heA heY => ?_
  obtain ⟨d,hdf,hdg,_⟩ := J.shared_tip h hA hY hf hfb hg hgb heA heY
  exact hfg _ hdf hdg

/-- Distinct partner endpoints force the remaining equal-key case
to be two red edges of one block incident with the shared vertex u. -/
theorem same_class_through (h : IsFeasible (triangles G) F)
    (hA : C.Incidence S A s(u, x) q) (hY : C.Incidence T Y s(u, y) l)
    (hf : f ∈ A) (hfb : f ∈ occupied (books (F \ C.B)))
    (hg : g ∈ Y) (hgb : g ∈ occupied (books (F \ C.B)))
    (hfg : ∀ z ∈ f, z ∉ g) (hr : r ∈ A) (hred : C.Red r)
    (hr' : r' ∈ Y) (hred' : C.Red r') (hkey : q = l) :
    u ∈ r ∧ u ∈ r' ∧ r ≠ r' ∧ ∃ i ∈ C.B, q = C.extra i ∧
      r ∈ insert (C.extra i) (support i) ∧ r' ∈ insert (C.extra i) (support i) := by
  subst l
  have hd := J.disjoint_of_partners h hA hY hf hfb hg hgb hfg
  have hne : r ≠ r' := fun he => disjoint_left.mp hd hr (he ▸ hr')
  have htag := hA.key_of_red h hr hred
  have htag' := hY.key_of_red h hr' hred'
  obtain ⟨i,hi,hri,hri'⟩ := (C.equal_keys htag htag').resolve_left hne
  have hfo := occupied_mono (show books (F \ C.B) ⊆ F \ C.B from filter_subset _ _) hfb
  have hgo := occupied_mono (show books (F \ C.B) ⊆ F \ C.B from filter_subset _ _) hgb
  have hfne := ne_of_mem_of_not_mem hfo (C.red_out h hred)
  have hgne := ne_of_mem_of_not_mem hgo (C.red_out h hred')
  have hu : OnGroup i u := by
    rcases triangle_two_edges hA.1 hA.demand_mem (by simp : u ∈ s(u, x)) hf hr hfne with hm | hm
    · have hm' := (triangle_two_edges hY.1 hY.demand_mem (by simp : u ∈ s(u, y))
        hg hr' hgne).resolve_left (hfg u hm)
      exact block_endpoint (C.closes i hi).1 hri' hm'
    · exact block_endpoint (C.closes i hi).1 hri hm
  exact ⟨hA.block_at h J.left hi hu hr hri,hY.block_at h J.right hi hu hr' hri',
    hne,i,hi,C.tag_block h hi hri htag,hri,hri'⟩

/-- Direct formulation for the two candidate triangles with base partners.
The red colors follow from the incidences and the base memberships. -/
theorem base_pair (h : IsFeasible (triangles G) F)
    (hA : C.Incidence S A s(u, x) q) (hY : C.Incidence T Y s(u, y) l)
    (ha : A = {s(u, x),f,r}) (hy : Y = {s(u, y),g,r'})
    (hf : f ∈ bases (F \ C.B)) (hg : g ∈ bases (F \ C.B))
    (hfg : ∀ z ∈ f, z ∉ g) :
    Disjoint A Y ∧ (q = l → u ∈ r ∧ u ∈ r' ∧ r ≠ r' ∧ ∃ i ∈ C.B, q = C.extra i ∧
      r ∈ insert (C.extra i) (support i) ∧ r' ∈ insert (C.extra i) (support i)) := by
  have hfb := core_subset (books (F \ C.B)) hf
  have hgb := core_subset (books (F \ C.B)) hg
  have hfa : f ∈ A := by simp [ha]
  have hgy : g ∈ Y := by simp [hy]
  have hred := (hA.red_third h (mem_sdiff.mp hA.2.2.2.1).1 (bases_subset _ hf) ha).1
  have hred' := (hY.red_third h (mem_sdiff.mp hY.2.2.2.1).1 (bases_subset _ hg) hy).1
  exact ⟨J.disjoint_of_partners h hA hY hfa hfb hgy hgb hfg,
    J.same_class_through h hA hY hfa hfb hgy hgb hfg (by simp [ha]) hred (by simp [hy]) hred'⟩

/-- A shared partner between arbitrary remaining demands forces the
exceptional pair ux,uy. -/
theorem transversal_shared_partner (h : IsOptimal (triangles G) F)
    {p : S → Finset (Sym2 V)} {t : T → Finset (Sym2 V)}
    {κ : S → Sym2 V} {ℓ : T → Sym2 V} {s₀ m : S} {t₀ n : T}
    (hp : C.Transversal S p κ) (ht : C.Transversal T t ℓ)
    (hs₀ : s₀.val = s(u, v)) (ht₀ : t₀.val = s(u, w))
    (hp₀ : p s₀ = W) (htw : t t₀ = W)
    (hm : m ≠ s₀) (hn : n ≠ t₀)
    (he : e ∈ occupied (F \ C.B)) (hem : e ∈ p m) (hen : e ∈ t n) :
    m.val = s(u, x) ∧ n.val = s(u, y) ∧ u ∈ e := by
  have hk : κ s₀ = k := by
    have h₀ := hp.2 s₀
    rw [hp₀] at h₀
    exact C.tag_unique h.feasible
      (h₀.key_of_red h.feasible (by rw [J.contact]; simp [tri]) J.red) J.tag
  have hl : ℓ t₀ = k := by
    have h₀ := ht.2 t₀
    rw [htw] at h₀
    exact C.tag_unique h.feasible
      (h₀.key_of_red h.feasible (by rw [J.contact]; simp [tri]) J.red) J.tag
  obtain ⟨a,ha,ham,hA,hAW,_⟩ := J.candidate h hp hs₀ hp₀ hk hm
  obtain ⟨b,hb,hbn,hY,hYW,_⟩ := J.flip.candidate h ht ht₀ htw hl hn
  obtain ⟨rfl,rfl,hu⟩ := J.shared_partner h ha hb hA hY hAW hYW he hem hen
  exact ⟨ham,hbn,hu⟩

end Joined
end ColorPlan
end Tuza

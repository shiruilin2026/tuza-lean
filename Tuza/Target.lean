import Tuza.TargetCases

/-!
# A block targeted by a base contact misses the single (§3.1)

The hypothesis on the source only asks that it is an ordinary book.
The input determining its target is supplied explicitly.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {g i : PageGroup (Sym2 V)}
  {S : Finset (Sym2 V)} {e f r d k : Sym2 V}

private theorem base_order {a t : V}
    (ht : {e,s(a, t),r} ∈ triangles G) :
    ∃ b, (e = s(a, b) ∧ r = s(b, t)) ∨ (e = s(t, b) ∧ r = s(b, a)) := by
  obtain ⟨u,v,w,_,_,_,heq⟩ := (mem_triangles G).mp ht
  obtain ⟨b,hb⟩ := page_form (show s(a, t) ∈ tri u v w by rw [← heq]; simp)
  have h := heq.trans hb
  have hc := triangles_triple G _ ht
  have he : e ≠ s(a, t) := by
    rintro rfl
    rw [insert_idem] at hc
    have hh := (card_le_two (a := s(a, t)) (b := r))
    omega
  have hr : r ≠ s(a, t) := by
    rintro rfl
    simp only [insert_eq_of_mem (mem_singleton_self _)] at hc
    have hh := (card_le_two (a := e) (b := s(a, t)))
    omega
  have her : e ≠ r := by
    rintro rfl
    rw [insert_comm,insert_eq_of_mem (mem_singleton_self _)] at hc
    have hh := (card_le_two (a := s(a, t)) (b := e))
    omega
  have he' : e ∈ tri a t b := by rw [← h]; simp
  have hr' : r ∈ tri a t b := by rw [← h]; simp
  simp only [tri_edges,mem_insert,mem_singleton] at he' hr'
  refine ⟨b,?_⟩
  rw [Sym2.eq_swap (a := b) (b := t),Sym2.eq_swap (a := b) (b := a)]
  grind only

/-- Orient the source and the single at their common vertex a. -/
theorem ValidGroup.base_contact_order (hg : ValidGroup (triangles G) g)
    (hgc : g.card = 2) (hd : d ∈ closings G g) (hf : f ∈ fixedEdges g)
    (hs : S ∈ triangles G) (he : e ∈ S) (ht : {e,f,r} ∈ triangles G) :
    ∃ a b c t x z : V, S = tri a b c ∧ g = {tri a t x,tri a t z} ∧
      e = s(a, b) ∧ f = s(a, t) ∧ r = s(b, t) ∧ d = s(x, z) ∧ x ≠ z := by
  obtain ⟨a,t,x,z,rfl,hxz,hbase⟩ := hg.shape hgc
  obtain rfl := mem_singleton.mp (closing_subset G a t x z hd)
  rw [fixed_pair,hbase,mem_singleton] at hf
  subst f
  obtain ⟨u,v,w,_,_,_,rfl⟩ := (mem_triangles G).mp hs
  obtain ⟨b,heq⟩ := base_order ht
  rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨c,hc⟩ := page_form he
    exact ⟨a,b,c,t,x,z,hc,rfl,rfl,rfl,rfl,rfl,hxz⟩
  · obtain ⟨c,hc⟩ := page_form he
    exact ⟨t,b,c,a,x,z,hc,by rw [tri_swap a t x,tri_swap a t z],rfl,Sym2.eq_swap,rfl,rfl,hxz⟩

/-- A base contact at an ordinary single cannot target a block containing
any vertex of the single. -/
theorem ColorPlan.target_misses_single (C : ColorPlan G F)
    (h : IsOptimal (triangles G) F) (hs : {S} ∈ F \ C.B) (he : e ∈ S)
    (hg : g ∈ books (F \ C.B)) (hf : f ∈ fixedEdges g)
    (hr : C.Red r) (ht : {e,f,r} ∈ triangles G)
    (hi : i ∈ C.B) (hd : d ∈ closings G g) (hdi : d ∈ insert (C.extra i) (support i))
    (v : V) : ¬ (OnGroup i v ∧ OnGroup {S} v) := by
  obtain ⟨hgO,hgc⟩ := mem_filter.mp hg
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have vg := h.feasible.valid _ (mem_sdiff.mp hgO).1
  have vi := h.feasible.valid i hiF
  have hk := (C.closes _ hi).1
  have hdis := C.rest_disjoint h.feasible hgO hi
  have hmiss := vg.target_miss hgc hf hd ht (by simp) vi hic hk hdi hdis
  have hri := disjoint_left.mp hmiss (by simp : r ∈ _)
  have hsT := (h.feasible.valid _ (mem_sdiff.mp hs).1).subset (mem_singleton_self _)
  obtain ⟨F',hopt,hsub,hi',hko,hro⟩ := C.free_red_keep_target h hi hr hri ht
    (by simp) (by simp : e ∈ _) (IsFeasible.single_sub hs he)
  obtain ⟨a,b,c,t,x,z,rfl,rfl,rfl,rfl,rfl,rfl,hxz⟩ :=
    vg.base_contact_order hgc hd hf hsT he ht
  rintro ⟨hv,ev,hev,hve⟩
  rw [support_singleton] at hev
  have hv' : OnGroup i b ∨ OnGroup i c := by
    rcases endpoint_of_tri hev hve with rfl | rfl | rfl
    · have hx := block_endpoint hk hdi (by simp : x ∈ s(x, z))
      have hax := tip_edge v t x
      have htri := vg.subset (by simp : tri v t x ∈ _)
      exact False.elim (disjoint_left.mp hdis
        (show s(v, x) ∈ support {tri v t x,tri v t z} by simp [tri_edges])
        (vi.block_contains hic hk hv hx (triangle_subset_edges G htri hax)))
    · exact .inl hv
    · exact .inr hv
  have htri : tri a b t ∈ triangles G := by
    rw [tri_edges,pair_comm s(b, t)]
    exact ht
  exact TargetExchange.impossible hopt (hsub hs) (hsub hgO) hi' hic hk hko
    hdi htri hro hxz hdis hv'

end Tuza

import Tuza.GuardStage

/-! # Tags shared between the two regular singles (Lemma 6.2)

Between the two singles every loose edge has the class of the common
contact. Any other class that appears on both demands must therefore
meet both singles at their common vertex.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R U : Finset (Sym2 V)} {m n a b r k e f s l t q : Sym2 V} {u v : V}

/-- Within one class every pair of distinct endpoints is a graph
edge in the same class. -/
theorem tag_join (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (hr : C.Tag r k) (ht : C.Tag t k) (hrG : r ∈ G.edgeSet)
    (hur : u ∈ r) (hvt : v ∈ t) (hne : u ≠ v) :
    s(u,v) ∈ G.edgeSet ∧ C.Tag s(u,v) k := by
  rcases hr with ⟨hr,rfl⟩ | ⟨i,hi,rfl,hri⟩
  · have he := C.exterior_tag ht hr
    subst t
    have heq := (Sym2.mem_and_mem_iff hne).mp (And.intro hur hvt)
    rw [← heq]
    exact ⟨hrG,ht⟩
  have hti : t ∈ insert (C.extra i) (support i) := by
    rcases ht with ⟨he,rfl⟩|⟨j,hj,he,htj⟩
    · exact False.elim (he (C.block_subset_extended hi (mem_insert_self _ _)))
    obtain rfl := C.injective hi hj he
    exact htj
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hv := h.valid _ hiF
  have hc := (C.closes _ hi).1
  have hm := hv.block_pair hic hc (block_endpoint hc hri hur) (block_endpoint hc hti hvt) hne
  exact ⟨hv.block_edge hc hm,.inr ⟨_,hi,rfl,hm⟩⟩

namespace GuardPair
variable (J : C.GuardPair S T m n R U a b r k)
include J

/-- A second common witness in another class would be a free triangle
after staging the exchange. -/
theorem common_class (h : IsOptimal (triangles G) F) (he : e ∈ S) (hf : f ∈ T)
    (hs : C.Tag s l) (hw : {e,f,s} ∈ triangles G) : k = l := by
  by_contra hkl
  have hneq : e ≠ a := by
    rintro rfl
    by_cases hfb : b = f
    · subst f
      have hrs := partner_of_same_red
        (show {e,r,b} ∈ triangles G by rw [pair_comm r b]; exact J.triad)
        (show {e,s,b} ∈ triangles G by rw [pair_comm s b]; exact hw)
      exact (C.tag_separation h.feasible J.tag hs hkl).1 hrs
    have hw' : {f,e,s} ∈ triangles G := by rwa [insert_comm]
    obtain ⟨_,_,_,_,_,hdis,_⟩ := C.expose_opposite h J.right.single J.second hf hfb
      J.flip.triad hw' (C.single_nonbase h.feasible J.left.single J.first)
      (C.single_nonbase h.feasible J.left.single he) J.tag hs hkl
    exact disjoint_left.mp hdis (by simp : e ∈ _) (by simp)
  obtain ⟨H,ho,hsub,hrH,hsH,hdis,_⟩ := C.expose_opposite h J.left.single J.first he hneq.symm
    J.triad hw (C.single_nonbase h.feasible J.right.single J.second)
    (C.single_nonbase h.feasible J.right.single hf) J.tag hs hkl
  have hfb : f ≠ b := fun heq => disjoint_left.mp hdis (by simp : b ∈ _) (by simp [heq])
  have J' : C.GuardPair S T m n R U e f s l :=
    ⟨J.left,J.right,J.sep,J.compat,he,hf,hw,hs⟩
  obtain ⟨A,ha,hcost,_,hos,hleft,hright⟩ := J.stage h.feasible ho.feasible hsub hrH
  have hsA : s ∉ occupied A := fun hm => hsH ((mem_insert.mp (hos hm)).resolve_left
    (C.tag_separation h.feasible hs J.tag (Ne.symm hkl)).1)
  have hfree : Disjoint ({e,f,s} : Finset _) (occupied A) := by
    simp [disjoint_insert_left,hleft e he hneq (J'.demand h.feasible),
      hright f hf hfb (J'.flip.demand h.feasible),hsA]
  have hv : ValidGroup (triangles G) {{e,f,s}} := .inl ⟨_,hw,rfl⟩
  have hsep : Disjoint (occupied {{{e,f,s}}}) (occupied A) := by simpa using hfree
  have hmax := ho.maximal (hv.feasible.union ha hsep)
  rw [score_union (hv.feasible.disjoint_of_occupied (triangles_triple G) hsep),score_single] at hmax
  omega

theorem shared_vertex (h : IsFeasible (triangles G) F) (he : e ∈ S) (hf : f ∈ T)
    (hu : u ∈ e) (hu' : u ∈ f) :
    u ∈ a ∧ u ∈ b ∧ u ∉ r := by
  obtain ⟨x,y,z,ha',hb',hr',heq⟩ := named_contact J.triad rfl
  have hxa : x ∈ a := by simp [ha']
  have hxb : x ∈ b := by simp [hb']
  have hxu : x = u := by
    by_contra hn
    exact disjoint_left.mp (J.separate h)
      (triangle_ends ((h.valid _ J.left.single).subset (mem_singleton_self _)) J.first he hxa hu hn)
      (triangle_ends ((h.valid _ J.right.single).subset (mem_singleton_self _)) J.second hf hxb hu' hn)
  subst x
  have hh := tri_distinct (show tri u y z ∈ triangles G by rw [← heq]; exact J.triad)
  exact ⟨hxa,hxb,by rw [hr',Sym2.mem_iff]; grind only⟩

/-- A loose cross edge would give a common witness at the two edges
joining its endpoints to the common vertex. -/
theorem cross_class (h : IsOptimal (triangles G) F) (he : e ∈ S) (hf : f ∈ T)
    (hu : u ∈ e) (hv : v ∈ f) (hedge : s(u,v) ∈ G.edgeSet)
    (htag : C.Tag s(u,v) l) : k = l := by
  obtain ⟨x,hxa,hxb⟩ := common_vertex_in_triangle J.triad (by simp : a ∈ _) (by simp : b ∈ _)
  have hS := (h.feasible.valid _ J.left.single).subset (mem_singleton_self _)
  have hT := (h.feasible.valid _ J.right.single).subset (mem_singleton_self _)
  have huv := (show G.Adj u v from hedge).ne
  have hne := C.tag_out h.feasible htag
  have hxu : x ≠ u := fun heq => hne (IsFeasible.single_sub (C.single_ordinary J.right.single)
    (triangle_ends hT J.second hf (heq ▸ hxb) hv huv))
  have hxv : x ≠ v := fun heq => hne (IsFeasible.single_sub (C.single_ordinary J.left.single)
    (triangle_ends hS he J.first hu (heq ▸ hxa) huv))
  have h₁ := triangle_ends hS J.first he hxa hu hxu
  have h₂ := triangle_ends hT J.second hf hxb hv hxv
  have hw := triangle_mem G (triangle_subset_edges G hS h₁) hedge
    (show G.Adj x v from triangle_subset_edges G hT h₂).symm
  rw [book_sides] at hw
  exact J.common_class h h₁ h₂ htag hw

/-- Through the common vertex, a different demand cannot use the
class of the common contact. A block would meet the single twice. -/
theorem no_common_tag (h : IsOptimal (triangles G) F) (he : e ∈ S) (hf : f ∈ T)
    (hea : e ≠ a) (hu : u ∈ e) (hu' : u ∈ f) : ¬ C.LooseKey e k := by
  rintro ⟨g,_,s,hs,hw⟩
  obtain ⟨x,hxa,hxr⟩ := common_vertex_in_triangle J.triad (by simp : a ∈ _) (by simp : r ∈ _)
  obtain ⟨y,hye,hys⟩ := common_vertex_in_triangle hw (by simp : e ∈ _) (by simp : s ∈ _)
  obtain ⟨hua,_,hun⟩ := J.shared_vertex h.feasible he hf hu hu'
  have hxy : x = y := by
    by_contra hx
    have ht := (C.tag_join h.feasible J.tag hs (triangle_subset_edges G J.triad (by simp))
      hxr hys hx).2
    exact C.tag_out h.feasible ht (IsFeasible.single_sub (C.single_ordinary J.left.single)
      (triangle_ends ((h.feasible.valid _ J.left.single).subset (mem_singleton_self _))
        J.first he hxa hye hx))
  subst y
  have hux : u ≠ x := fun heq => hun (heq.symm ▸ hxr)
  exact hea (((Sym2.mem_and_mem_iff hux).mp ⟨hu,hye⟩).trans
    ((Sym2.mem_and_mem_iff hux).mp ⟨hua,hxa⟩).symm)

end GuardPair
end Tuza.ColorPlan

import Tuza.ListKeys

/-!
# Exterior keys on the lists of a single (§4.3)

An exterior key names just one graph edge. Its intersections with
the single can involve only one vertex, and together with the demand
it determines the partner edge.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S T U : Finset (Sym2 V)}
    {e f g a b r : Sym2 V}

/-- The demand and the red edge determine the entire triangle. -/
theorem contact_of_same_red (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,a}) (hU : U = {e,g,a}) : T = U := by
  by_contra hn
  have hT' : T = {e,a,f} := by rw [hT,pair_comm f a]
  have hU' : U = {e,a,g} := by rw [hU,pair_comm g a]
  exact contact_partner_ne ht hu hn hT' hU' rfl

theorem partner_of_same_red (ht : {e,f,a} ∈ triangles G) (hu : {e,g,a} ∈ triangles G) :
    f = g := by
  have heq := contact_of_same_red ht hu rfl rfl
  have hmem : f ∈ ({e,g,a} : Finset (Sym2 V)) := by rw [← heq]; simp
  have h3 := triangles_triple G _ ht
  have h2 : ({e,a} : Finset (Sym2 V)).card ≤ 2 := card_le_two
  rw [mem_insert,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|h|rfl
  · rw [insert_idem] at h3
    omega
  · exact h
  · rw [insert_eq_of_mem (mem_singleton_self f)] at h3
    omega

namespace ColorPlan
variable (C : ColorPlan G F)

/-- No edge in a block can carry an exterior key. -/
theorem exterior_tag (hr : C.Tag r a) (hex : a ∉ extended G F) : r = a := by
  rcases hr with ⟨_,he⟩|⟨i,hi,rfl,_⟩
  · exact he
  exact False.elim (hex (C.block_subset_extended hi (mem_insert_self _ _)))

theorem exterior_basic (_h : IsFeasible (triangles G) F)
    (ha : C.LooseKey e a) (hex : a ∉ extended G F) : C.BasicKey e a := by
  obtain ⟨f,hf,r,hr,ht⟩ := ha
  exact ⟨hex,f,hf,C.exterior_tag hr hex ▸ ht⟩

/-- At a fixed demand the exterior red edge determines the triangle.
Conversely the triangle determines this edge whenever the partner
is ordinary, even if that partner is a base. -/
theorem basic_triangle_iff (hs : {S} ∈ F) (he : e ∈ S)
    (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,a}) (hU : U = {e,g,b})
    (hg : g ∈ occupied (F \ C.B)) (ha : a ∉ extended G F) :
    a = b ↔ T = U := by
  constructor
  · rintro rfl
    exact contact_of_same_red ht hu hT hU
  · intro heq
    have hm : a ∈ U := by rw [← heq,hT]; simp
    rw [hU,mem_insert,mem_insert,mem_singleton] at hm
    have hna : a ∉ occupied F := fun ho => ha (mem_union_left _ ho)
    exact (hm.resolve_left (ne_of_mem_of_not_mem (IsFeasible.single_sub hs he) hna).symm)
      |>.resolve_left (ne_of_mem_of_not_mem (in_old_support hg) hna).symm

/-- A basic partner cannot be a released base. -/
theorem basic_not_base (_h : IsOptimal (triangles G) F) (_hs : {S} ∈ F) (_he : e ∈ S)
    (ha : C.BasicKey e a) (hb : C.BaseKey e a) : False := by
  obtain ⟨hex,f,hf,ht⟩ := ha
  obtain ⟨g,d,r,⟨i,hi,hgi,_⟩,hr,_,hu⟩ := hb
  rw [C.exterior_tag hr hex] at hu
  obtain rfl := partner_of_same_red ht hu
  exact (mem_sdiff.mp hf).2 (mem_biUnion.mpr ⟨i,C.ordinary hi,hgi⟩)

/-- Every appearance of an exterior key uses an endpoint of the named
edge, even if the contact is known only through its class tag. -/
theorem exterior_meets (ha : C.AnyKey e a) (hex : a ∉ extended G F) :
    ∃ v ∈ e, v ∈ a := by
  obtain ⟨f,r,hr,ht⟩ : ∃ f r, C.Tag r a ∧ {e,f,r} ∈ triangles G := by
    rcases ha with ⟨f,_,r,hr,ht⟩|⟨f,_,r,_,hr,_,ht⟩
    · exact ⟨f,r,hr,ht⟩
    · exact ⟨f,r,hr,ht⟩
  rw [C.exterior_tag hr hex] at ht
  exact common_vertex_in_triangle ht (by simp) (by simp)

/-- All demands on one single bearing the same exterior key pass
through the same vertex. -/
theorem exterior_vertex (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (ha : C.AnyKey e a) (hex : a ∉ extended G F) :
    ∃ v ∈ a, v ∈ e ∧ ∀ f ∈ S, C.AnyKey f a → v ∈ f := by
  obtain ⟨v,hve,hva⟩ := C.exterior_meets ha hex
  refine ⟨v,hva,hve,?_⟩
  intro f hf hb
  obtain ⟨w,hwf,hwa⟩ := C.exterior_meets hb hex
  by_cases hn : v = w
  · exact hn.symm ▸ hwf
  have hS := (h.valid _ hs).subset (mem_singleton_self _)
  have heq : a = s(v,w) := Sym2.eq_of_ne_mem hn hva hwa (by simp) (by simp)
  have hm : a ∈ S := heq.symm ▸ triangle_ends hS he hf hve hwf hn
  exact False.elim (hex (mem_union_left _ (IsFeasible.single_sub hs hm)))

/-- An exterior key cannot appear on all three lists of a single. -/
theorem exterior_pair (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (ha : C.AnyKey e a) (hb : C.AnyKey f a) (hc : C.AnyKey g a)
    (hex : a ∉ extended G F) : False := by
  obtain ⟨v,_,hve,hall⟩ := C.exterior_vertex h.feasible hs he ha hex
  have hvf := hall f hf hb
  have hvg := hall g hg hc
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := triangle_common_order hS he hf hef
  have hxyz := tri_distinct hS
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hg
  have hgz := (hg.resolve_left heg.symm).resolve_left hfg.symm
  rw [hgz,Sym2.mem_iff] at hvg
  rw [Sym2.mem_iff] at hve hvf
  grind only

end ColorPlan
end Tuza

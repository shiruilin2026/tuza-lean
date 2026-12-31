import Tuza.GuardContact
import Tuza.DominateSelect

/-! # Witness selection across a regular single (§13)

A tagged edge joining the two singles gives a second common contact.
Consequently a demand using the class of the common contact cannot
also use a different exterior red incident to the other single.
-/
namespace Tuza.ColorPlan.GuardAt
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r k e f g s l t q : Sym2 V} {u v : V}
  (J : C.GuardAt S T m R a b r k) (h : IsOptimal (triangles G) F)
include J h

theorem common_key (he : e ∈ S) (hf : f ∈ T)
    (hs : C.Tag s l) (hw : {e,f,s} ∈ triangles G) : k = l := by
  by_contra hkl
  have hea : e ≠ a := by
    rintro rfl
    by_cases hfb : b = f
    · subst f
      have hrs := partner_of_same_red
        (show {e,r,b} ∈ triangles G by rw [pair_comm r b]; exact J.triad)
        (show {e,s,b} ∈ triangles G by rw [pair_comm s b]; exact hw)
      exact (C.tag_separation h.feasible J.tag hs hkl).1 hrs
    have hw' : {f,e,s} ∈ triangles G := by rw [insert_comm]; exact hw
    obtain ⟨_,_,_,_,_,hd,_⟩ := C.expose_opposite h J.other J.second hf hfb
      (by rw [insert_comm]; exact J.triad) hw'
      (C.single_nonbase h.feasible J.regular.single J.first)
      (C.single_nonbase h.feasible J.regular.single he) J.tag hs hkl
    exact disjoint_left.mp hd (by simp : e ∈ _) (by simp)
  have W : C.LooseWitness e f s l := ⟨C.single_nonbase h.feasible J.other hf,hs,hw⟩
  have hem : e ≠ m := fun hh => J.regular.clear l (hh ▸ W.key)
  exact J.witness_external h he hea hem W hkl hf

theorem cross_key (he : e ∈ S) (hf : f ∈ T)
    (hu : u ∈ e) (hv : v ∈ f) (hedge : s(u,v) ∈ G.edgeSet)
    (htag : C.Tag s(u,v) l) : k = l := by
  obtain ⟨x,hxa,hxb⟩ := common_vertex_in_triangle J.triad (by simp : a ∈ _) (by simp : b ∈ _)
  have hS := (h.feasible.valid _ J.regular.single).subset (mem_singleton_self _)
  have hT := (h.feasible.valid _ J.other).subset (mem_singleton_self _)
  have huv := (show G.Adj u v from hedge).ne
  have hne := C.tag_out h.feasible htag
  have hxu : x ≠ u := fun heq => hne (IsFeasible.single_sub (C.single_ordinary J.other)
    (triangle_ends hT J.second hf (heq ▸ hxb) hv huv))
  have hxv : x ≠ v := fun heq => hne (IsFeasible.single_sub (C.single_ordinary J.regular.single)
    (triangle_ends hS he J.first hu (heq ▸ hxa) huv))
  have h₁ := triangle_ends hS J.first he hxa hu hxu
  have h₂ := triangle_ends hT J.second hf hxb hv hxv
  have hw := triangle_mem G (triangle_subset_edges G hS h₁) hedge
    (show G.Adj x v from triangle_subset_edges G hT h₂).symm
  rw [book_sides] at hw
  exact J.common_key h h₁ h₂ htag hw

theorem shared_no_key (he : e ∈ S) (hf : f ∈ T) (hea : e ≠ a)
    (hu : u ∈ e) (hu' : u ∈ f) : ¬ C.LooseKey e k := by
  obtain ⟨x,y,z,rfl,rfl,rfl,hw⟩ := named_contact J.triad rfl
  have hxy := (tri_distinct (show tri x y z ∈ triangles G by rw [← hw]; exact J.triad)).1
  have hxu : x = u := by
    by_contra hn
    exact disjoint_left.mp (J.sep h.feasible)
      (triangle_ends ((h.feasible.valid _ J.regular.single).subset (mem_singleton_self _))
        J.first he (by simp) hu hn)
      (triangle_ends ((h.feasible.valid _ J.other).subset (mem_singleton_self _))
        J.second hf (by simp) hu' hn)
  subst u
  rintro ⟨g,_,s,hs,ht⟩
  obtain ⟨v,hve,hvs⟩ := common_vertex_in_triangle ht (by simp : e ∈ _) (by simp : s ∈ _)
  have hyv : y = v := C.tag_same_vertex h.feasible J.regular.single J.first he J.tag hs
    (by simp) (by simp) hve hvs
  exact hea ((Sym2.mem_and_mem_iff hxy).mp ⟨hu,hyv.symm ▸ hve⟩)

theorem no_both (he : e ∈ S) (hea : e ≠ a) (hf : f ∈ T) (ht : C.Tag t q)
    (hJ : {f,g,t} ∈ triangles G) (hneq : k ≠ q)
    (hk : C.LooseKey e k) (hq : C.LooseKey e q) : False := by
  obtain ⟨_,_,s,hs,hw⟩ := hq
  obtain ⟨u,hue,hus⟩ := common_vertex_in_triangle hw (by simp : e ∈ _) (by simp : s ∈ _)
  obtain ⟨v,hvf,hvt⟩ := common_vertex_in_triangle hJ (by simp : f ∈ _) (by simp : t ∈ _)
  have huv : u ≠ v := fun hh => J.shared_no_key h he hf hea hue (hh.symm ▸ hvf) hk
  obtain ⟨hadj,htag⟩ := C.tag_join h.feasible hs ht
    (triangle_subset_edges G hw (by simp)) hus hvt huv
  exact hneq (J.cross_key h he hf hue hvf hadj htag)

theorem select_off (hf : f ∈ T) (ht : C.Tag t q) (hJ : {f,g,t} ∈ triangles G)
    (hneq : k ≠ q) :
    ∃ e ∈ S, e ≠ a ∧ e ≠ m ∧ ∃ p s l, C.LooseWitness e p s l ∧ k ≠ l ∧ l ≠ q := by
  obtain ⟨e,he,hea,hem⟩ := J.other_demand h.feasible
  have W := J.regular.lists e he hem
  refine ⟨e,he,hea,hem,?_⟩
  by_cases hk : C.LooseKey e k
  · obtain ⟨l,hl,hlk⟩ := W.avoid k
    obtain ⟨p,s,A⟩ := hl.witness
    exact ⟨_,_,_,A,hlk.symm,fun hh => J.no_both h he hea hf ht hJ hneq hk (hh ▸ hl)⟩
  obtain ⟨l,hl,hlq⟩ := W.avoid q
  obtain ⟨p,s,A⟩ := hl.witness
  exact ⟨_,_,_,A,fun hh => hk (hh.symm ▸ hl),hlq⟩

end Tuza.ColorPlan.GuardAt

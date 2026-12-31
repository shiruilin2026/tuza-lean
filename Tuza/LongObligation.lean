import Tuza.BasicPage
import Tuza.OptionLengths
import Tuza.OpposingSpoke

/-! # The additional obligations on the long demand of a single short spoke (§13.4) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U R : Finset (Sym2 V)} {f g w r a b k m : Sym2 V} {P : PageGroup (Sym2 V)}

/-- The broader list of §13 also counts exterior options on released bases. -/
noncomputable def longObligations (C : ColorPlan G F) (f r : Sym2 V) :=
  C.obligations f r ∪ C.exteriorBases f

namespace ShortSpoke
variable (A : C.ShortSpoke S f g w r P) (h : IsOptimal (triangles G) F)
include A h

theorem long_form (ht : T ∈ C.longObligations f r) :
    (∃ a, T = {f,a,r} ∧ T ∈ triangles G) ∨
    ∃ a t, T = {f,a,t} ∧ T ∈ triangles G ∧ C.OrdinarySpoke a ∧
      t ∉ extended G F ∧ r ≠ t := by
  rcases mem_union.mp ht with ht|ht
  · exact A.form (mem_obligations.mp ht)
  obtain ⟨ht,t,hmt,hout⟩ := mem_exteriorBases.mp ht
  obtain ⟨ht,a,d,u,hc,hu,rfl⟩ := C.mem_baseTriangles.mp ht
  have hf := mem_union_left (supplement G F) (IsFeasible.single_sub A.single A.first)
  have ha := mem_union_left (supplement G F) (in_old_support (core_subset _ hc.base_core))
  rw [mem_insert,mem_insert,mem_singleton] at hmt
  obtain rfl := (hmt.resolve_left (ne_of_mem_of_not_mem hf hout).symm).resolve_left
    (ne_of_mem_of_not_mem ha hout).symm
  have heq := C.base_spoke_class h A.single A.first A.second A.diff ht A.triangle rfl rfl
    hc hu (l := t) (.inl ⟨hout,rfl⟩) A.tag (mem_sdiff.mp A.ordinary.nonbase).1 A.off
  exact .inl ⟨a,by rw [heq],ht⟩

theorem long_unique : (C.longObligations f r).card ≤ 1 := by
  refine card_le_one.mpr fun T ht U hu => ?_
  rcases A.long_form h ht with ⟨a,rfl,ht⟩|⟨a,t,rfl,ht,ha,hout,hne⟩ <;>
    rcases A.long_form h hu with ⟨b,rfl,hu⟩|⟨b,l,rfl,hu,hb,hout',hne'⟩
  · exact contact_of_same_red ht hu rfl rfl
  · obtain ⟨p,hpr,hpf⟩ := common_vertex_in_triangle ht (by simp : r ∈ _) (by simp : f ∈ _)
    exact False.elim ((A.common_vertex h hu hb hout' hne').1 p hpr hpf)
  · obtain ⟨p,hpr,hpf⟩ := common_vertex_in_triangle hu (by simp : r ∈ _) (by simp : f ∈ _)
    exact False.elim ((A.common_vertex h ht ha hout hne).1 p hpr hpf)
  obtain rfl := A.other_spoke_unique h ht ha hout hne hu hb hout' hne'
  exact by_contra fun hne => contact_partner_ne ht hu hne rfl rfl rfl

theorem same_red_exclusion (ht : {f,a,r} ∈ triangles G)
    (W : C.CommonContact S T f b k) (hk : k ∉ extended G F) (hne : k ≠ r)
    (L : C.Regular T m R) : w ∉ R := by
  obtain ⟨x,z,d,rfl,rfl,rfl,hform⟩ := named_contact A.triangle rfl
  have hnd := tri_distinct (show tri x z d ∈ triangles G by rw [← hform]; exact A.triangle)
  have hdf : d ∉ f := fun hh => C.tip_outside h.feasible A.single A.second A.triangle A.tag
    (by simp : d ∈ s(x,d)) (by simp) ⟨_,by simpa using A.first,hh⟩
  obtain ⟨p,hpf,hpr⟩ := common_vertex_in_triangle ht (by simp : f ∈ _) (by simp : s(z,d) ∈ _)
  have hpz := (Sym2.mem_iff.mp hpr).resolve_right fun hh => hdf (hh ▸ hpf)
  have hzf : z ∈ f := hpz ▸ hpf
  have hxf : x ∉ f := fun hh => A.diff ((Sym2.mem_and_mem_iff hnd.1).mp ⟨hh,hzf⟩)
  intro hw
  obtain ⟨v,hv,hvm⟩ := common_vertex_in_triangle L.triangle hw L.chosen
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · obtain ⟨c,hcf,hcb⟩ := common_vertex_in_triangle W.triad (by simp : f ∈ _) (by simp : b ∈ _)
    have hvc : v ≠ c := fun hh => hxf (hh.symm ▸ hcf)
    exact disjoint_left.mp (W.separate h.feasible)
      (triangle_ends ((h.feasible.valid _ W.first).subset (mem_singleton_self _))
        A.second W.left (by simp) hcf hvc)
      (triangle_ends ((h.feasible.valid _ W.second).subset (mem_singleton_self _))
        L.unused W.right hvm hcb hvc)
  have hvz : s(v,z) ∈ G.edgeSet := by rw [eq_swap]; exact triangle_subset_edges G A.triangle (by simp)
  exact hne ((W.swap.guard L (k := k) (.inl ⟨hk,rfl⟩)).cross_key h L.unused A.first hvm hzf hvz
    (by rw [eq_swap]; exact A.tag))

end ShortSpoke
end Tuza.ColorPlan

import Tuza.ShortSpoke
import Tuza.FanBound
import Tuza.MergedShared

/-! # At most one obligation, and the contact to a two-book fan (Lemma 9.3) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U : Finset (Sym2 V)}
    {f g w r a b t l : Sym2 V} {P Q R : PageGroup (Sym2 V)}
    {x y z u : V}

noncomputable def obligations (C : ColorPlan G F) (f r : Sym2 V) : Finset (Finset (Sym2 V)) := by
  classical
  exact univ.filter (C.Obligation f r)

@[simp] theorem mem_obligations : T ∈ C.obligations f r ↔ C.Obligation f r T := by
  simp [obligations]

namespace ShortSpoke
variable (A : C.ShortSpoke S f g w r P) (h : IsOptimal (triangles G) F)
include A

theorem form (ht : C.Obligation f r T) :
    (∃ a, T = {f,a,r} ∧ T ∈ triangles G) ∨
    ∃ a t, T = {f,a,t} ∧ T ∈ triangles G ∧ C.OrdinarySpoke a ∧
      t ∉ extended G F ∧ r ≠ t := by
  rcases ht with ⟨ht,a,t,ha,hout,rfl⟩|⟨ht,hr⟩
  · by_cases heq : r = t
    · subst t
      exact .inl ⟨a,rfl,ht⟩
    exact .inr ⟨a,t,rfl,ht,ha,hout,heq⟩
  obtain ⟨ht,a,ha,t,_,rfl⟩ := C.mem_basicTriangles.mp ht
  have hf := mem_union_left (supplement G F) (IsFeasible.single_sub A.single A.first)
  have ha' := mem_union_left (supplement G F)
    (occupied_mono (show F \ C.B ⊆ F from sdiff_subset) (mem_sdiff.mp ha).1)
  rw [mem_insert,mem_insert,mem_singleton] at hr
  have heq := (hr.resolve_left (ne_of_mem_of_not_mem hf A.outer).symm).resolve_left
    (ne_of_mem_of_not_mem ha' A.outer).symm
  exact .inl ⟨a,by rw [heq],ht⟩

include h
theorem other_spoke_unique (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t)
    (hl : {f,b,l} ∈ triangles G) (hb : C.OrdinarySpoke b)
    (hout' : l ∉ extended G F) (hne' : r ≠ l) : a = b := by
  obtain ⟨_,p,hpf,hpw,hpa⟩ := A.common_vertex h ht ha hout hne
  obtain ⟨_,q,hqf,hqw,hqb⟩ := A.common_vertex h hl hb hout' hne'
  have heq : p = q := by
    by_contra hn
    have hfw := Sym2.eq_of_ne_mem hn hpf hqf hpw hqw
    exact A.off (hfw ▸ (show f ∈ core (F \ C.B) from
      mem_biUnion.mpr ⟨_,C.single_ordinary A.single,by simpa using A.first⟩))
  subst q
  obtain ⟨u,rfl⟩ := mk_from_mem hpw
  obtain ⟨v,rfl⟩ := mk_from_mem hpa
  obtain ⟨w,rfl⟩ := mk_from_mem hqb
  have hpv := (show G.Adj p v from triangle_subset_edges G ht (by simp : s(p, v) ∈ _)).ne
  have hpw := (show G.Adj p w from triangle_subset_edges G hl (by simp : s(p, w) ∈ _)).ne
  have he := (h.feasible.mono sdiff_subset).opposed_unique
    (A.opposite h ht ha hout hne).2 (A.opposite h hl hb hout' hne').2
    A.off ha.off_ordinary_core hb.off_ordinary_core hpv hpw
  rw [he]

theorem obligation_unique (ht : C.Obligation f r T) (hu : C.Obligation f r U) : T = U := by
  rcases A.form ht with ⟨a,rfl,ht⟩|⟨a,t,rfl,ht,ha,hout,hne⟩ <;>
    rcases A.form hu with ⟨b,rfl,hu⟩|⟨b,l,rfl,hu,hb,hout',hne'⟩
  · exact contact_of_same_red ht hu rfl rfl
  · obtain ⟨p,hpr,hpf⟩ := common_vertex_in_triangle ht (by simp : r ∈ _) (by simp : f ∈ _)
    exact False.elim ((A.common_vertex h hu hb hout' hne').1 p hpr hpf)
  · obtain ⟨p,hpr,hpf⟩ := common_vertex_in_triangle hu (by simp : r ∈ _) (by simp : f ∈ _)
    exact False.elim ((A.common_vertex h ht ha hout hne).1 p hpr hpf)
  obtain rfl := A.other_spoke_unique h ht ha hout hne hu hb hout' hne'
  exact by_contra fun hne => contact_partner_ne ht hu hne rfl rfl rfl

theorem basic_page : (C.obligations f r).card ≤ 1 :=
  card_le_one.mpr fun _ ht _ hu => A.obligation_unique h (mem_obligations.mp ht)
    (mem_obligations.mp hu)

/-- If the paired spokes of the fan are in different books, the long
contact must have the exterior red of the short spoke. -/
theorem fan_obligation (J : C.FanJoin x y z u Q R S f t) (hn : Q ≠ R) :
    r = t ∧ {s(y, z),f,t} ∈ C.obligations f r := by
  have heq := J.priority_spoke h hn A.second A.diff.symm A.ordinary A.outer A.triangle
  refine ⟨heq,mem_obligations.mpr (.inr ⟨C.mem_basicTriangles.mpr
    ⟨J.contact,_,C.single_nonbase h.feasible J.fan.single (by simp [tri] : s(y, z) ∈ _),
      t,J.exterior,insert_comm _ _ _⟩,by simp [heq]⟩)⟩

end ShortSpoke
end Tuza.ColorPlan

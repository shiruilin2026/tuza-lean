import Tuza.SpokeFan
import Tuza.MergedRequests

/-! # A contact between the long edge of a fan and another single (§10.1)

The paired exterior edge misses the neighboring single. Thus any
contact at a different demand of the neighbor that uses a different
red edge can be paired with a short contact of the fan, provided their
ordinary partners are distinct.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {T : Finset (Sym2 V)}
    {a x y u v : V} {g t e b r : Sym2 V} {P Q i : PageGroup (Sym2 V)}

structure FanJoin (C : ColorPlan G F) (a x y u : V) (P Q : PageGroup (Sym2 V))
    (T : Finset (Sym2 V)) (g t : Sym2 V) : Prop where
  fan : C.SpokeFan a x y u P Q
  other : {T} ∈ F
  demand : g ∈ T
  exterior : t ∉ extended G F
  contact : {s(x,y),g,t} ∈ triangles G

namespace FanJoin
variable (J : C.FanJoin a x y u P Q T g t) (h : IsFeasible (triangles G) F)
include J

theorem flip : C.FanJoin a y x u Q P T g t :=
  ⟨J.fan.flip,J.other,J.demand,J.exterior,by rw [Sym2.eq_swap]; exact J.contact⟩

include h

theorem separate : Disjoint (tri a x y) T := by
  have hn : {tri a x y} ≠ ({T} : PageGroup _) := by
    intro hh
    exact C.tagged_partner_out h J.fan.single (by simp [tri]) J.contact
      (a := t) (.inl ⟨J.exterior,rfl⟩) ((singleton_injective hh).symm ▸ J.demand)
  simpa only [Function.onFun,support_singleton] using h.disjoint J.fan.single J.other hn

theorem paired_far (he : e ∈ T) : Apart s(a,u) e := by
  intro v hv hv'
  obtain ⟨p,hp,hpg⟩ := common_vertex_in_triangle J.contact
    (by simp : s(x,y) ∈ _) (by simp : g ∈ _)
  have hpv : p ≠ v := fun hh => J.fan.red_misses v hv (hh ▸ hp)
  have hT := (h.valid _ J.other).subset (mem_singleton_self _)
  have hpv' := triangle_ends hT J.demand he hpg hv' hpv
  have hcore : s(p,v) ∈ core (F \ C.B) :=
    mem_biUnion.mpr ⟨_,C.single_ordinary J.other,by simpa using hpv'⟩
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · apply disjoint_right.mp (J.separate h) hpv'
    rcases Sym2.mem_iff.mp hp with rfl|rfl
    · rw [Sym2.eq_swap]; simp [tri]
    · simp [tri]
  rcases Sym2.mem_iff.mp hp with rfl|rfl
  · exact J.fan.offLeft hcore
  exact J.fan.offRight hcore

theorem other_red (he : e ∈ T) (ht : {e,b,r} ∈ triangles G) : s(a,u) ≠ r := by
  rintro rfl
  obtain ⟨p,hp,hp'⟩ := common_vertex_in_triangle ht
    (by simp : s(a,u) ∈ _) (by simp : e ∈ _)
  exact J.paired_far h he p hp hp'

omit J h [Fintype V] in
private theorem triple_clear {O : Finset (Sym2 V)}
    {f g t p q r : Sym2 V} (hf : f ∈ O) (hg : g ∈ O) (ht : t ∉ O)
    (hp : p ∈ O) (hq : q ∈ O) (hr : r ∉ O)
    (hfp : f ≠ p) (hfq : f ≠ q) (hgp : g ≠ p) (hgq : g ≠ q) (htr : t ≠ r) :
    Disjoint ({f,g,t} : Finset _) {p,q,r} := by
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
  grind only

theorem requests (he : e ∈ T) (heg : e ≠ g)
    (hi : i ∈ books (F \ C.B)) (hbi : b ∈ support i) (hr : C.Red r)
    (ht : {e,b,r} ∈ triangles G) (hrt : r ≠ t) (hbx : b ≠ s(x,u)) :
    C.MergedRequests {{tri a x y},{T}}
      {{s(x,y),g,t},{s(a,x),s(x,u),s(a,u)},{e,b,r}} b s(x,u) r := by
  have hf : s(x,y) ∈ tri a x y := by simp [tri]
  have ha : s(a,x) ∈ tri a x y := by simp [tri]
  have hs := C.single_ordinary J.fan.single
  have ho := C.single_ordinary J.other
  have hfo := IsFeasible.single_sub hs hf
  have hao := IsFeasible.single_sub hs ha
  have hgo := IsFeasible.single_sub ho J.demand
  have heo := IsFeasible.single_sub ho he
  have hbo := support_subset_occupied (mem_filter.mp hi).1 hbi
  have hxo := support_subset_occupied (mem_filter.mp J.fan.first).1 J.fan.left
  have hro := C.red_out h hr
  have hto := C.tag_out h (z := t) (l' := t) (.inl ⟨J.exterior,rfl⟩)
  have huo := C.tag_out h (z := s(a,u)) (l' := s(a,u)) (.inl ⟨J.fan.outer,rfl⟩)
  have miss {S : Finset (Sym2 V)} (hS : {S} ∈ F) {l} (hl : l ∈ S)
      {P} (hP : P ∈ books (F \ C.B)) {q} (hq : q ∈ support P) : l ≠ q := by
    obtain ⟨hP,hc⟩ := mem_filter.mp hP
    have hn : {S} ≠ P := by rintro rfl; simp at hc
    rintro rfl
    exact disjoint_left.mp (h.disjoint hS (mem_sdiff.mp hP).1 hn) (by simpa using hl) hq
  have diff {p q} (hp : p ∈ tri a x y) (hq : q ∈ T) : p ≠ q :=
    fun hh => disjoint_left.mp (J.separate h) hp (hh.symm ▸ hq)
  have hn := J.fan.distinct h
  simp at hn
  have d₁ := triple_clear hfo hgo hto hao hxo huo
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
    (miss J.fan.single hf J.fan.first J.fan.left) (diff ha J.demand).symm
    (miss J.other J.demand J.fan.first J.fan.left) (J.fan.red_ne J.contact).symm
  have d₂ := triple_clear hfo hgo hto heo hbo hro (diff hf he)
    (miss J.fan.single hf hi hbi) heg.symm (miss J.other J.demand hi hbi) hrt.symm
  have d₃ := triple_clear hao hxo huo heo hbo hro (diff ha he)
    (miss J.fan.single ha hi hbi) (miss J.other he J.fan.first J.fan.left).symm
    hbx.symm (J.other_red h he ht)
  refine ⟨⟨insert_subset hs (singleton_subset_iff.mpr ho),by simp⟩,?_,?_,hr,?_⟩
  · refine IsPacking.insert ?_ J.contact (by simp only [forall_mem_insert,mem_singleton,forall_eq]; exact ⟨d₁,d₂⟩)
    refine IsPacking.insert ?_ J.fan.contact (by simp only [mem_singleton,forall_eq]; exact d₃)
    exact (empty_packing _).insert ht (by simp)
  · have neq {S U : Finset (Sym2 V)} (hs : S ∈ triangles G) (hd : Disjoint S U) :
        S ≠ U := by
      obtain ⟨p,hp⟩ := (triangles_triple G).ne hs
      exact fun hh => disjoint_left.mp hd hp (hh ▸ hp)
    have hne : {tri a x y} ≠ ({T} : PageGroup _) := fun hh =>
      diff hf (singleton_injective hh ▸ hf) rfl
    simp [score,books,hne,neq J.contact d₁,neq J.contact d₂,neq J.fan.contact d₃]
  · intro z hz hz'
    have hzt := ne_of_mem_of_not_mem hz' J.exterior
    have hzu := ne_of_mem_of_not_mem hz' J.fan.outer
    simp only [biUnion_insert,singleton_biUnion,id_eq,occupied,mem_insert,mem_singleton,
      mem_union,support_singleton] at hz ⊢
    have hg := J.demand
    grind only

end FanJoin
end Tuza.ColorPlan

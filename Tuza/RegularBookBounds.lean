import Tuza.RegularCapacity

/-! # Spokes reserved for choices at a single with a book contact

For a marked spoke, even if several choices survive, both spokes of
every local choice are charged to the same six capacities. For a
released base the input consumes a capacity and the choice is unique.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {x y z d u v w : V} {i j p q : PageGroup (Sym2 V)}
    {T : Finset (Sym2 V)} {e f r : Sym2 V}

/-- Two distinct nonfixed edges incident to the same base endpoint
meet opposite pages. -/
theorem IsFeasible.through_base (h : IsFeasible (triangles G) F)
    (hj : j ∈ books F) (hb : s(d,w) ∈ fixedEdges j)
    (he : e ∈ support j) (hf : f ∈ support j)
    (hen : e ∉ core F) (hfn : f ∉ core F) (hd : d ∈ e) (hd' : d ∈ f)
    (hne : e ≠ f) : Tuza.Opposed F e f := by
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  have hv := h.valid _ hj
  have no (t) (ht : t ∈ j) (het : e ∈ t) (hft : f ∈ t) : False := by
    have hbe : s(d,w) ≠ e := fun hq => hen (mem_biUnion.mpr ⟨j,hj,hq ▸ hb⟩)
    have hbf : s(d,w) ≠ f := fun hq => hfn (mem_biUnion.mpr ⟨j,hj,hq ▸ hb⟩)
    have ht' : {s(d,w),e,f} = t := eq_of_subset_of_card_le
      (insert_subset ((mem_fixed_iff.mp hb).2 t ht)
        (insert_subset het (singleton_subset_iff.mpr hft)))
      (by rw [triangles_triple _ _ (hv.subset ht)]; simp [hbe,hbf,hne])
    obtain ⟨a,b,c,ha,he,hf,htri⟩ := named_contact (hv.subset ht) ht'.symm
    have hdist := tri_distinct (show tri a b c ∈ triangles G by rw [← htri]; exact hv.subset ht)
    rw [he,Sym2.mem_iff] at hd
    rw [hf,Sym2.mem_iff] at hd'
    rw [Sym2.eq_iff] at ha
    grind only
  refine ⟨j,hj,he,hf,?_⟩
  obtain ⟨t,s,_,rfl⟩ := card_eq_two.mp hc
  rw [support_pair,mem_union] at he hf
  have nt := no t (by simp)
  have ns := no s (by simp)
  intro g hg
  rw [mem_insert,mem_singleton] at hg
  grind only

namespace ColorPlan
variable {C : ColorPlan G F}

namespace BookRows
variable (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
include L h

/-- If another choice exists, the contact tip supplies one of the choices,
and the same tip appears on the right. -/
theorem spoke_alternatives (A : C.SpokeAt x z u) (B : C.OrdinaryChoice x y v p q) :
    (v = d ∨ Tuza.Opposed (F \ C.B) s(x,d) s(x,v)) ∧
    (v = d ∨ Tuza.Opposed (F \ C.B) s(y,d) s(y,v)) := by
  by_cases hne : v = d
  · exact ⟨.inl hne,.inl hne⟩
  have hr : C.SpokeAt y z u := by_contra fun hn => hne (L.unique_choice h A hn B)
  have hcase : u = d ∨ u = v := by
    by_contra! hn
    obtain ⟨_,_,_,hu⟩ := A.spoke
    exact hne ((h.feasible.mono sdiff_subset).opposed_unique
      (((L.at_choice B).location h A).2.resolve_left hn.2).symm
      ((L.location h A).2.resolve_left hn.1).symm hu B.first_spoke L.choice.first_spoke
      (tri_distinct B.triangle).2.2.symm (tri_distinct L.choice.triangle).2.2.symm)
  rcases hcase with rfl|rfl
  · exact ⟨.inr (((L.at_choice B).location h A).2.resolve_left (Ne.symm hne)).symm,
      .inr (((L.at_choice B).swap.location h hr).2.resolve_left (Ne.symm hne)).symm⟩
  exact ⟨(L.location h A).2,(L.swap.location h hr).2⟩

theorem base_target (ht : {s(x,z),f,r} ∈ triangles G) (hc : C.Calls f e) (hr : C.Red r) :
    d ∈ e ∧ e ∈ support j ∧ ∃ w, s(d,w) ∈ fixedEdges j := by
  obtain ⟨k,htr⟩ := C.tag_of_red hr
  have hk : C.BaseKey s(x,z) k := ⟨f,e,r,hc,htr,hr,ht⟩
  obtain ⟨m,hm,hf,he⟩ := hc
  obtain ⟨l,⟨w,hw,a,ha,hu⟩,hl⟩ := L.right.avoid k
  have hxy := (tri_distinct ((h.feasible.valid _ L.single).subset (mem_singleton_self _))).1
  have hne : s(x,z) ≠ s(y,z) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  obtain ⟨P,hp,hpn,hwp⟩ := C.base_loose_single h L.single (tip_edge _ _ _)
    (by simp [tri]) hne hk hw ha hu hl
  obtain ⟨β,α,t,hxz,rfl,rfl,hform⟩ := named_contact ht rfl
  have ht' : tri β α t ∈ triangles G := hform ▸ ht
  exact (C.base_rigid h L.single L.choice hxz.symm ht' hm hf he hr htr
    hp hpn hu rfl hwp ha hl.symm).2.2

/-- The input is on the opposite page from the second spoke. -/
theorem base_conflict (A : T ∈ C.baseTriangles s(x,z))
    (hs : Disjoint (tri x y d) (supplement G F)) :
    ∃ e ∈ C.conflictSet s(y,d), e ∈ supplement G F := by
  obtain ⟨ht,f,e,r,hc,hr,rfl⟩ := C.mem_baseTriangles.mp A
  obtain ⟨hd,he,w,hb⟩ := L.base_target h ht hc hr
  have hn := C.calls_free h.feasible hc
  obtain ⟨m,hm,_,hem⟩ := hc
  have hj := (mem_filter.mp L.choice.right).1
  have hsub : e ∈ supplement G F := by
    obtain ⟨hm',hcm⟩ := mem_filter.mp (C.ordinary hm)
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr
      ⟨m,mem_filter.mpr ⟨(mem_sdiff.mp hm').1,hcm⟩,hem⟩,?_⟩
    intro hec
    obtain ⟨b,hb,heb⟩ := mem_biUnion.mp hec
    have hbj := h.feasible.owner hb (mem_sdiff.mp hj).1 (fixed_subset _ heb) he
    exact hn (mem_biUnion.mpr ⟨b,hbj.symm ▸ hj,heb⟩)
  refine ⟨e,mem_conflictSet.mpr (.inr ⟨hn,?_⟩),hsub⟩
  exact (h.feasible.mono sdiff_subset).through_base L.choice.right hb L.choice.second he
    L.choice.second_spoke hn (by simp) hd (fun hq =>
      disjoint_left.mp hs (by rw [← hq]; simp [tri]) hsub)

/-- Applying the rigid input incidence to both choices forces their tips
to coincide. Otherwise the input itself would be the fixed edge. -/
theorem base_unique_choice (A : T ∈ C.baseTriangles s(x,z)) (B : C.OrdinaryChoice x y v p q) :
    v = d := by
  obtain ⟨ht,f,e,r,hc,hr,rfl⟩ := C.mem_baseTriangles.mp A
  obtain ⟨hd,he,w,hb⟩ := L.base_target h ht hc hr
  obtain ⟨hv,he',u,hu⟩ := (L.at_choice B).base_target h ht hc hr
  have hO : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
  obtain ⟨hj,hcj⟩ := mem_filter.mp L.choice.right
  obtain rfl := hO.owner hj (mem_filter.mp B.right).1 he he'
  have hn := (hO.valid _ hj).fixed_card (triangles_triple G)
  rw [ite_eq_left hcj] at hn
  have eq := card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ hb _ hu
  by_contra hne
  have heq : e = s(d,v) := Sym2.eq_of_ne_mem (Ne.symm hne) hd hv (by simp) (by simp)
  have hw : w = v := by rw [Sym2.eq_iff] at eq; grind only
  rw [hw,← heq] at hb
  exact C.calls_free h.feasible hc (mem_biUnion.mpr ⟨_,hj,hb⟩)

end BookRows
end ColorPlan
end Tuza

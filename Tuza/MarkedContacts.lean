import Tuza.Released

/-! # Red contacts avoiding ordinary bases

A marked block edge is exterior to the ordinary family, including its
closings. After rotating the blocks away from the triangle, every group
it meets is ordinary. This allows the partner to be recorded using the
ordinary family alone, independently of the orientation of the blocks.
-/

namespace Tuza.ColorPlan
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {T : Finset (Sym2 V)} {r : Sym2 V}
  (C : ColorPlan G F)

/-- Red edges are exterior even to the enlarged ordinary support. -/
theorem red_external (h : IsFeasible (triangles G) F) (hred : C.Red r) :
    r ∉ extended G (F \ C.B) := by
  intro hm
  have hs := (mem_union.mp hm).resolve_left (C.red_out h hred)
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp (mem_sdiff.mp hs).1
  rcases hred with hout | hmark
  · have hiF : i ∈ books F :=
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    have hcore : r ∉ core F := fun hc => hout (mem_union_left _ (core_subset _ hc))
    exact hout (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨i,hiF,hr⟩,hcore⟩))
  · exact disjoint_left.mp (C.noInput _ hi) hmark hr

/-- A red triangle avoiding every ordinary base has a single end and an
ordinary partner. The coloring can include releases elsewhere. -/
theorem marked_contact (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hn : C.Nonface T) (hc : Disjoint T (bases (F \ C.B)))
    (hr : r ∈ T) (hred : C.Red r) :
    ∃ S : Finset (Sym2 V), {S} ∈ F \ C.B ∧ ∃ e ∈ S, ∃ f ∈ occupied (F \ C.B),
      f ∉ S ∧ T = {e,f,r} ∧ HasPartner ((F \ C.B) \ {{S}}) T := by
  obtain ⟨F',ho,hsub,hback,_⟩ := C.orient_nonface h ht hn
  have hrest : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
  have hout := C.red_external h.feasible hred
  have hro : r ∉ occupied F' := fun hm => C.red_out h.feasible hred (hback r hr hm)
  have hle : (T ∩ occupied F').card ≤ 2 := by
    have hs : T ∩ occupied F' ⊆ T.erase r := by
      intro x hx
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_inter.mp hx).2 hro,(mem_inter.mp hx).1⟩
    apply (card_le_card hs).trans
    rw [card_erase_of_mem hr,triangles_triple G _ ht]
  obtain ⟨g,hg,hall⟩ := ho.meets_all_pages (triangles_triple G) ht hle
  have hg' : g ∈ F \ C.B := by
    obtain ⟨u,hu⟩ := (ho.feasible.valid g hg).nonempty
    obtain ⟨a,ha,hau⟩ := not_disjoint_iff.mp (hall u hu)
    have hag := subset_support hu hau
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp (hback a ha (support_subset_occupied hg hag))
    exact ho.feasible.owner (hsub hi) hg hai hag ▸ hi
  obtain ⟨e,he,he'⟩ := hrest.common_edge ht hr hout hg' hall
  have hne : g.card ≠ 2 := fun h₂ => disjoint_left.mp hc he
    (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg',h₂⟩,he'⟩)
  obtain ⟨S,rfl⟩ : ∃ S, g = {S} := by
    rcases hrest.valid g hg' with ⟨S,_,rfl⟩ | ⟨t,_,v,_,htv,_,rfl⟩
    · exact ⟨S,rfl⟩
    · exact False.elim (hne (card_pair htv))
  rw [fixed_single] at he'
  have htwo := ho.single_two (triangles_triple G) hg he' ht he
  have hns : ¬ T ∩ occupied F' ⊆ {e} := by
    intro hs
    have hle' := card_le_card hs
    rw [card_singleton] at hle'
    omega
  obtain ⟨f,hf,hfe⟩ := not_subset.mp hns
  have hef : e ≠ f := fun h => hfe (mem_singleton.mpr h.symm)
  obtain ⟨hfT,hf'⟩ := mem_inter.mp hf
  have hfR := hback f hfT hf'
  have hfr := ne_of_mem_of_not_mem hf' hro
  have her := ne_of_mem_of_not_mem (IsFeasible.single_sub hg he') hro
  have heq : T = {e,f,r} := (eq_of_subset_of_card_le
    (insert_subset he (insert_subset hfT (singleton_subset_iff.mpr hr)))
    (by simp [triangles_triple G T ht,card_insert_of_notMem,hef,hfr,her])).symm
  obtain ⟨hfs,hp⟩ := hrest.partner (K := ∅) ht hr hout (by simpa using hc)
    hg' he' he (by simpa using hfR) hfT hef heq
  exact ⟨S,hg',e,he',f,hfR,hfs,heq,hp⟩

end Tuza.ColorPlan

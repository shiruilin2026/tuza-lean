import Tuza.DominateSelect
import Tuza.GuardStage

/-! # The four-triangle trade in Lemma 6.3

The first three triangles are inserted as singles. The fourth may
share its partner edge with any of these singles and still contributes
at least one extra point.
-/
namespace Tuza
open Finset Sym2

section Trade
variable {E : Type*} [DecidableEq E] {M P : Finset (Finset E)}
    {F D : GroupFamily E} {X : Finset E} {e g t : E}

/-- If the packing pays for deleting D and freeing X, a further
witness meeting only one nonbase edge makes the trade profitable. -/
theorem IsOptimal.last_witness (h : IsOptimal M F) (h3 : TripleSystem M)
    (hd : D ⊆ F) (hp : IsPacking M P)
    (hfree : ∀ a ∈ P.biUnion id, a ∈ occupied F → a ∈ occupied D ∨ a ∈ X)
    (hbudget : score D + X.card ≤ 3 * P.card)
    (hz : {e,g,t} ∈ M) (hg : g ∉ bases F)
    (he : e ∉ occupied (F \ D) ∪ P.biUnion id)
    (ht : t ∉ occupied (F \ D) ∪ P.biUnion id) : ¬ Avoidable F X := by
  intro hav
  have hav' : Avoidable (F \ D) X := fun i hi => hav i (mem_sdiff.mp hi).1
  obtain ⟨B,hb,ho,hbs,hcost,_⟩ := (h.feasible.mono sdiff_subset).trim_avoiding h3 hav'
  have hsep : Disjoint (occupied (allSingles P)) (occupied B) := by
    rw [occupied_allSingles]
    refine disjoint_left.mpr fun a ha haB => ?_
    obtain ⟨her,hn⟩ := mem_sdiff.mp (ho haB)
    exact (hfree a ha (occupied_mono sdiff_subset her)).elim
      (fun hm => disjoint_left.mp (h.feasible.disjoint_parts hd) hm her) hn
  have ha := hp.feasible.union hb hsep
  have hn : g ∉ bases (allSingles P ∪ B) := by
    intro hm
    obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hm
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      simp at hic
    obtain ⟨j,hj,hgj⟩ := mem_biUnion.mp (hbs (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hic⟩,hgi⟩))
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    exact hg (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hjc⟩,hgj⟩)
  have hsub : occupied (allSingles P ∪ B) ⊆ occupied (F \ D) ∪ P.biUnion id := by
    rw [occupied_union,occupied_allSingles,union_comm]
    exact union_subset_union (Subset.trans ho sdiff_subset) (Subset.refl _)
  have hq := (empty_packing _).insert hz (by simp)
  have hgain := h.free_gain h3 ha hq (by
    intro u hu
    obtain rfl := mem_singleton.mp hu
    apply ha.free_or_partner _ hn
    intro a hat hao
    have hm := hsub hao
    simp only [mem_insert,mem_singleton] at hat
    grind only)
  have hle : (X ∩ occupied (F \ D)).card ≤ X.card := card_le_card inter_subset_left
  have hold := score_union (show Disjoint D (F \ D) from disjoint_sdiff)
  rw [union_sdiff_of_subset hd] at hold
  rw [score_union (hp.feasible.disjoint_of_occupied h3 hsep),score_allSingles] at hgain
  simp only [insert_empty_eq,card_singleton] at hgain
  omega

end Trade

namespace ColorPlan.Neighbor
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {T R : Finset (Sym2 V)} {m w r k e t l : Sym2 V} {x y z d : V}
    {P : PageGroup (Sym2 V)} (J : C.Neighbor x y z d P T m R w r k)
include J

theorem spoke_clear (h : IsFeasible (triangles G) F) : s(x,d) ∉ R := by
  intro he
  obtain ⟨u,hu,hum⟩ := common_vertex_in_triangle J.regular.triangle he J.regular.chosen
  have hn := J.outside h J.regular.unused
  exact (Sym2.mem_iff.mp hu).elim (fun hx => hn.1 (hx ▸ hum)) (fun hd => hn.2 (hd ▸ hum))

theorem distinct_triangles (h : IsFeasible (triangles G) F) :
    Disjoint R (tri x z d) ∧ Disjoint R ({s(y,z),w,r} : Finset _) ∧
    Disjoint (tri x z d) ({s(y,z),w,r} : Finset _) := by
  have hsep := J.separate h
  have hs (a) (ha : a ∈ tri x y z) : a ∈ core (F \ C.B) :=
    mem_biUnion.mpr ⟨_,C.single_ordinary J.single,by simpa using ha⟩
  have ht (a) (ha : a ∈ T) : a ∈ core (F \ C.B) :=
    mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by simpa using ha⟩
  have hclear (a) (ha : a ∈ tri x y z) : a ∉ R := fun hm =>
    disjoint_left.mp hsep ha ((J.regular.only_single hm (hs a ha)).symm ▸ J.regular.unused)
  have hxz := tip_edge x y z
  have hyz : s(y,z) ∈ tri x y z := by simp [tri]
  have htag : C.Tag s(z,d) s(z,d) := .inl ⟨J.exterior,rfl⟩
  have hd := C.tag_out h htag
  have hr := C.tag_out h J.tag
  refine ⟨disjoint_right.mpr ?_,disjoint_right.mpr ?_,disjoint_left.mpr ?_⟩
  · intro a ha hm
    simp only [book_sides,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hclear _ hxz hm
    · exact J.spoke_clear h hm
    · exact hd (J.regular.occupied hm)
  · intro a ha hm
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hclear _ hyz hm
    · exact J.demand_ne h (J.regular.only_single hm (ht _ J.demand))
    · exact hr (J.regular.occupied hm)
  · intro a ha ha'
    have hxy := (tri_distinct ((h.valid _ J.single).subset (mem_singleton_self _))).1
    have h₁ : s(x,z) ≠ s(y,z) := by simp only [Ne,Sym2.eq_iff]; grind only
    have h₂ : s(x,z) ≠ w := fun eq => disjoint_left.mp hsep hxz (eq.symm ▸ J.demand)
    have h₃ : s(x,z) ≠ r := fun eq => hr (core_subset _ (eq ▸ hs _ hxz))
    have h₄ : s(x,d) ≠ s(y,z) := fun eq => J.spoke (eq.symm ▸ hs _ hyz)
    have h₅ : s(x,d) ≠ w := fun eq => J.spoke (eq.symm ▸ ht _ J.demand)
    have h₆ : s(x,d) ≠ r := fun eq => hr
      (eq ▸ support_subset_occupied (mem_filter.mp J.book).1 J.partner)
    have h₇ : s(z,d) ≠ s(y,z) := fun eq => hd (core_subset _ (eq.symm ▸ hs _ hyz))
    have h₈ : s(z,d) ≠ w := fun eq => hd (core_subset _ (eq.symm ▸ ht _ J.demand))
    have h₉ := (C.tag_separation h J.tag htag (J.key_ne h)).1
    simp only [book_sides,mem_insert,mem_singleton] at ha ha'
    grind only

theorem demand_clear (h : IsFeasible (triangles G) F)
    (he : e ∈ T) (hew : e ≠ w) (hem : e ≠ m) :
    e ∉ R ∪ (tri x z d ∪ ({s(y,z),w,r} : Finset _)) := by
  have hec : e ∈ core (F \ C.B) :=
    mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by simpa using he⟩
  have hne := disjoint_right.mp (J.separate h) he
  have htag : C.Tag s(z,d) s(z,d) := .inl ⟨J.exterior,rfl⟩
  intro hm
  simp only [mem_union,book_sides,mem_insert,mem_singleton] at hm
  rcases hm with hR | (rfl|rfl|rfl) | rfl|hw|rfl
  · exact hem (J.regular.only_single hR hec)
  · exact hne (tip_edge _ _ _)
  · exact J.spoke hec
  · exact C.tag_out h htag (core_subset _ hec)
  · exact hne (by simp [tri])
  · exact hew hw
  · exact C.tag_out h J.tag (core_subset _ hec)

theorem mark_clear (h : IsFeasible (triangles G) F)
    (ht : C.Tag t l) (hl : l ≠ k) (hl' : l ≠ s(z,d)) :
    t ∉ R ∪ (tri x z d ∪ ({s(y,z),w,r} : Finset _)) := by
  have hs := IsFeasible.single_sub (C.single_ordinary J.single)
  have hn := C.tag_out h ht
  have htag : C.Tag s(z,d) s(z,d) := .inl ⟨J.exterior,rfl⟩
  intro hm
  simp only [mem_union,book_sides,mem_insert,mem_singleton] at hm
  rcases hm with hR | (rfl|rfl|rfl) | rfl|rfl|htr
  · exact hn (J.regular.occupied hR)
  · exact hn (hs (tip_edge _ _ _))
  · exact hn (support_subset_occupied (mem_filter.mp J.book).1 J.partner)
  · exact hl' (C.tag_exterior J.exterior ht).symm
  · exact hn (hs (by simp [tri]))
  · exact hn (IsFeasible.single_sub (C.single_ordinary J.regular.single) J.demand)
  · exact (C.tag_separation h ht J.tag hl).1 htr

end ColorPlan.Neighbor
end Tuza

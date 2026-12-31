import Tuza.ReservedPair
import Tuza.ThreeOrdinaryChord

/-! # Choosing nonbase witnesses away from a chord (§5)

An ordinary strong single or fan can avoid an exterior chord, and
keeps a basic witness when the chord is in a block. A reserve-strong
single can instead choose between two distinct blocks.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b c x y z u v : V} {r s t k l m : Sym2 V} (h : IsOptimal (triangles G) F)

/-- If r and s use different blocks, t cannot conflict with both. -/
theorem Separate.either_side (hrs : C.Separate r s) (hf : IsFeasible (triangles G) F)
    (t : Sym2 V) : C.Separate r t ∨ C.Separate s t := by
  by_cases hrt : C.Separate r t
  · exact .inl hrt
  unfold Separate at hrt
  push Not at hrt
  obtain ⟨i,hi,hri,hti⟩ := hrt
  right
  intro j hj hsj htj
  obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1 (mem_filter.mp (C.sub hj)).1 hti htj
  exact hrs _ hi hri hsj

/-- Two reserves can avoid any specified block and its requested edge. -/
theorem ReservedFirst.off_request (A : C.ReservedFirst a b x)
    (hf : IsFeasible (triangles G) F) (t : Sym2 V) :
    ∃ u r, C.OpenTip a x u r ∧ r ≠ t ∧ C.Separate r t := by
  obtain ⟨i,j,hi,hj,hne⟩ := A.marks
  obtain ⟨u,r,hr,wu⟩ := hi.open_in
  obtain ⟨v,s,hs,wv⟩ := hj.open_in
  have hsep := Separate.of_distinct hf hi.1 hj.1 hne hr hs
  rcases hsep.either_side hf t with hh|hh
  · exact ⟨u,r,wu,fun he => hh i hi.1 hr (he ▸ hr),hh⟩
  exact ⟨v,s,wv,fun he => hh j hj.1 hs (he ▸ hs),hh⟩

/-- Two endpoints of a block determine an edge in its zone. -/
theorem edge_in_zone (hf : IsFeasible (triangles G) F) {i : PageGroup (Sym2 V)}
    (hi : i ∈ C.B) (hxi : OnGroup i x) (hyi : OnGroup i y) (hne : x ≠ y) :
    s(x, y) ∈ C.zone i := by
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  rw [zone,ite_eq_left hi]
  exact (hf.valid _ hiF).block_pair hic (C.closes i hi).1 hxi hyi hne

theorem OpenTip.meets_demand (wu : C.OpenTip a x u r) {i : PageGroup (Sym2 V)}
    (hr : r ∈ C.zone i) : OnGroup i a ∨ OnGroup i x := by
  rcases wu.side with he|he
  · exact .inl (zone_on hr (by simp [he]))
  exact .inr (zone_on hr (by simp [he]))

include h

/-- Expose three requests without occupying any new exterior edge. -/
theorem expose_separate_three (C : ColorPlan G F) (hr : C.Tag r k)
    (hs : C.Tag s l) (ht : C.Tag t m) (hrs : C.Separate r s)
    (hrt : C.Separate r t) (hst : C.Separate s t) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      r ∉ occupied H ∧ s ∉ occupied H ∧ t ∉ occupied H := by
  have hR (i) (hi : i ∈ C.B) : (({r,s,t} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have h₁ := hrs i hi
    have h₂ := hrt i hi
    have h₃ := hst i hi
    refine card_le_one.mpr ?_
    intro d hd e he
    simp only [mem_inter,mem_insert,mem_singleton] at hd he
    grind only
  obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_sparse h hR
  exact ⟨H,ho,hsub,hback,hout _ (by simp) (C.tag_out h.feasible hr),
    hout _ (by simp) (C.tag_out h.feasible hs),hout _ (by simp) (C.tag_out h.feasible ht)⟩

theorem NonbasePair.long_side (A : C.NonbasePair a b x) (hs : {tri a b x} ∈ F) :
    Two (C.HasBasicTip a x) ∨ Two (C.HasBasicTip b x) := by
  rcases A with A|A|A
  · exact A.long_basic h hs
  · obtain ⟨u,v,_,hu,hv,_,huv,_⟩ := A.long
    exact .inr ⟨u,v,hu,hv,huv⟩
  obtain ⟨u,v,_,hu,hv,_,huv,_⟩ := A.long
  exact .inl ⟨u,v,hu,hv,huv⟩

/-- A demand at the end of the remaining path can avoid the chord
and its entire block. -/
theorem NonbasePair.end_off_chord (A : C.NonbasePair a b x) (hs : {tri a b x} ∈ F)
    (hxy : s(x, y) ∈ G.edgeSet) :
    ∃ u r, C.OpenTip b x u r ∧ r ≠ s(x, y) ∧ C.Separate r s(x, y) := by
  rcases A with A|A|A
  · by_cases he : s(x, y) ∈ extended G F
    · obtain ⟨_,u,_,⟨r,hr⟩,_⟩ := A.basic_neighbors h hs
      exact ⟨u,r,hr.openTip,fun hh => hr.2.1 (hh.symm ▸ he),.of_out hr.2.1⟩
    obtain ⟨u,r,wu,hr⟩ := A.off_outer h hs (show OuterEdge G F x y from ⟨hxy,he⟩)
    exact ⟨u,r,wu,hr,(Separate.of_out he).flip⟩
  · obtain ⟨u,⟨r,hr⟩,huy,_⟩ := A.long.avoid y y
    refine ⟨u,r,hr.openTip,fun heq => ?_,.of_out hr.2.1⟩
    obtain ⟨_,_,he⟩ := hr.openTip.edge
    have hm := (hr.openTip.ends he).2
    rw [heq,Sym2.mem_iff] at hm
    exact huy (hm.resolve_left (tri_distinct hr.1).2.1.symm)
  exact A.off_request h.feasible _

/-- Two distinct tips on one single, with at least one basic witness. -/
theorem NonbasePair.basic_open_neighbors (A : C.NonbasePair a b x) (hs : {tri a b x} ∈ F) :
    ∃ u v r s, C.OpenTip a x u r ∧ C.OpenTip b x v s ∧ u ≠ v ∧
      (r ∉ extended G F ∨ s ∉ extended G F) := by
  rcases A with A|A|A
  · obtain ⟨u,v,⟨r,hr⟩,⟨s,hs⟩,huv⟩ := A.basic_neighbors h hs
    exact ⟨u,v,r,s,hr.openTip,hs.openTip,huv,.inl hr.2.1⟩
  · obtain ⟨u,_,r,_,wu,_⟩ := A.options h.feasible
    obtain ⟨v,⟨s,hs⟩,hvu,_⟩ := A.long.avoid u u
    exact ⟨u,v,r,s,wu,hs.openTip,hvu.symm,.inr hs.2.1⟩
  obtain ⟨v,_,s,_,wv,_⟩ := A.options h.feasible
  obtain ⟨u,⟨r,hr⟩,huv,_⟩ := A.long.avoid v v
  exact ⟨u,v,r,s,hr.openTip,wv,huv,.inl hr.2.1⟩

end Tuza.ColorPlan

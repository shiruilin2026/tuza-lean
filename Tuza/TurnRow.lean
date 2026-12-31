import Tuza.MergedRequests
import Tuza.GuardRows

/-! # An explicit replacement using one released base (§9) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {L : List (Sym2 V)} {c : ℕ}

include h in
theorem Calls.orient (hc : C.Calls f d) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧ d ∉ core H := by
  obtain ⟨H,ho,hsub,hocc,hout⟩ := C.expose_sparse h (R := {d}) (by
    intro i _
    exact (card_le_card inter_subset_left).trans (card_singleton _).le)
  refine ⟨H,ho,hsub,hocc,?_⟩
  intro hm
  have hh : d ∈ occupied (F \ C.B) := by_contra fun he' =>
    hout _ (by simp) he' (core_subset H hm)
  obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hh
  obtain ⟨j,hj,hd'⟩ := mem_biUnion.mp hm
  obtain rfl := ho.feasible.owner (hsub hi) hj hd (fixed_subset _ hd')
  exact C.calls_free h.feasible hc (mem_biUnion.mpr ⟨_,hi,hd'⟩)

include h in
theorem Calls.turn_row (hc : C.Calls f d) (hs : D ⊆ F \ C.B)
    (row : Replacement L c) (hn : L.Nodup) (hcost : score D + 1 < c)
    (hd : d ∉ occupied D)
    (he : ∀ e ∈ L, e ∈ occupied D ∨ e = f ∨ (e ∈ G.edgeSet ∧ e ∉ extended G F)) : False := by
  obtain ⟨H,ho,hsub,hocc,hout⟩ := hc.orient h
  have hD := hs.trans hsub
  by_cases hfo : f ∈ occupied D
  · refine ho.no_replacement hD row hn (by omega) ?_
    intro e hm
    rcases he e hm with hh|rfl|hh
    · exact .inl hh
    · exact .inl hfo
    exact .inr ⟨hh.1,fun hx => hh.2 (hocc hx)⟩
  have h3 := triangles_triple G
  have hrest := ho.feasible.mono (show H \ D ⊆ H from sdiff_subset)
  obtain ⟨i,hi,hfi,hdi⟩ := hc.source hsub
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  have hi' : i ∈ books (H \ D) := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hi,fun hh => hfo (support_subset_occupied hh (fixed_subset _ hfi))⟩,hic⟩
  have hd' : d ∉ core (H \ D) := by
    intro hh
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hh
    exact hout (mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hx⟩)
  obtain ⟨A,hA,hback,hfree,_,hbill⟩ := hrest.turn_at_cost hi' hdi hd'
  have hgraph (e) (hm : e ∈ L) : e ∈ G.edgeSet := by
    rcases he e hm with ho'|rfl|hh
    · obtain ⟨j,hj,hej⟩ := mem_biUnion.mp ho'
      exact ho.feasible.support_edge (hD hj) hej
    · exact ho.feasible.support_edge hi (fixed_subset _ hfi)
    exact hh.1
  obtain ⟨B,hB,hsc,hpool⟩ := row G hn hgraph
  have hdis : Disjoint (occupied B) (occupied A) := by
    apply disjoint_left.mpr
    intro x hx hxA
    have hm := hback hxA
    rcases he x (hpool _ hx) with hx|rfl|hx
    · rcases mem_insert.mp hm with rfl|hm
      · exact hd hx
      · exact disjoint_left.mp (ho.feasible.disjoint_parts hD) hx hm
    · exact disjoint_left.mp hfree hxA hfi
    rcases mem_insert.mp hm with rfl|hm
    · exact hx.2 hc.extended_mem
    exact hx.2 (hocc (in_old_support hm))
  obtain ⟨hnew,hscore⟩ := hB.paste_score h3 hA hdis
  have hle := ho.maximal hnew
  have hsum := score_union (show Disjoint D (H \ D) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset hD] at hsum
  omega

end Tuza.ColorPlan


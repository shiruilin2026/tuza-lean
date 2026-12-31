import Tuza.MergedExpose
import Tuza.DistinctBranches
import Tuza.InsideBase

/-! # The three obstruction rules preceding Lemma 9.2 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

theorem Calls.base_core (hc : C.Calls f d) : f ∈ core (F \ C.B) := by
  obtain ⟨i,hi,hf,_⟩ := hc
  exact mem_biUnion.mpr ⟨i,(mem_filter.mp (C.ordinary hi)).1,hf⟩

theorem Calls.source (hc : C.Calls f d) (hsub : F \ C.B ⊆ H) :
    ∃ i ∈ books H, f ∈ fixedEdges i ∧ d ∈ closings G i := by
  obtain ⟨i,hi,hf,hd⟩ := hc
  obtain ⟨hi,hic⟩ := mem_filter.mp (C.ordinary hi)
  exact ⟨i,mem_filter.mpr ⟨hsub hi,hic⟩,hf,hd⟩

theorem OrdinarySpoke.off_ordinary_core (w : C.OrdinarySpoke f) : f ∉ core (F \ C.B) := by
  obtain ⟨_,_,_,hh⟩ := w
  exact hh

/-- The packing can use the two partner edges, at most one red edge
inside the extended set, and any number of exterior edges. -/
structure MergedRequests (C : ColorPlan G F) (D : GroupFamily (Sym2 V))
    (P : Finset (Finset (Sym2 V))) (f g r : Sym2 V) : Prop where
  single : DeletedSingles D (F \ C.B)
  packing : IsPacking (triangles G) P
  gain : score D + 3 ≤ 3 * P.card
  red : C.Red r
  bound : ∀ x ∈ P.biUnion id, x ∈ extended G F → x ∈ occupied D ∨ x = f ∨ x = g ∨ x = r

namespace MergedRequests
variable (A : C.MergedRequests D P f g r)
include A

theorem swap : C.MergedRequests D P g f r :=
  ⟨A.single,A.packing,A.gain,A.red,fun x hx hh => by have := A.bound x hx hh; tauto⟩

theorem deleted (hsub : F \ C.B ⊆ H) : DeletedSingles D H :=
  ⟨A.single.1.trans hsub,A.single.2⟩

theorem outside (hback : occupied H ⊆ extended G F) (hfree : r ∉ occupied H)
    (x) (hx : x ∈ P.biUnion id) (ho : x ∈ occupied H) :
    x ∈ occupied D ∨ x = f ∨ x = g := by
  rcases A.bound x hx (hback ho) with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  exact (hfree (h ▸ ho)).elim

include h in
theorem misses (hf : C.Calls f d) (hne : d ≠ g) : d ∉ P.biUnion id := by
  intro hd
  have hn := C.calls_free h.feasible hf
  rcases A.bound d hd hf.extended_mem with hh|hh|hh|hh
  · exact hn (A.single.core_mem hh)
  · exact hn (hh.symm ▸ hf.base_core)
  · exact hne hh
  · exact hf.cannot_be_red (hh.symm ▸ A.red)

include h in
theorem spokes (hf : C.OrdinarySpoke f) (hg : C.OrdinarySpoke g) :
    C.Opposed f g := by
  suffices C.Clashes f g from this.spoke h.feasible hg
  by_contra hn
  obtain ⟨H,ho,hsub,hback,hfree,hav⟩ := expose_merged h A.red hf.off_ordinary_core hg.off_ordinary_core
    (.spoke h.feasible hf) (.spoke h.feasible hg) hn
  exact ho.forced_requests (A.deleted hsub).1 A.packing A.gain (A.outside hback hfree) hav

include h in
theorem base_spoke (hf : C.Calls f d) (hg : C.OrdinarySpoke g)
    (hs : C.Separate r d) (hne : d ≠ g) : C.Opposed d g := by
  suffices C.Clashes d g from this.spoke h.feasible hg
  by_contra hn
  obtain ⟨H,ho,hsub,hback,hfree,hav⟩ := expose_merged h A.red (C.calls_free h.feasible hf)
    hg.off_ordinary_core hs (.spoke h.feasible hg) hn
  obtain ⟨i,hi,hfi,hdi⟩ := hf.source hsub
  have hd := A.deleted hsub
  refine ho.turn_forced_requests hd.1 A.packing A.gain hi (hd.not_book hi) hdi
    (A.misses h hf hne) hne ?_ hav
  intro x hx hm
  rcases A.outside hback hfree x hx hm with hh|hh|hh
  · exact .inl hh
  · exact .inr (.inl (hh.symm ▸ hfi))
  · exact .inr (.inr hh)


include h hinj in
theorem two_bases (hf : C.Calls f d) (hg : C.Calls g e)
    (hs : C.Separate r d) (ht : C.Separate r e) (hne : f ≠ g) : C.Clashes d e := by
  by_contra hn
  have hd := C.calls_free h.feasible hf
  have he := C.calls_free h.feasible hg
  obtain ⟨H,ho,hsub,hback,hfree,hav⟩ := expose_merged h A.red hd he hs ht hn
  obtain ⟨i,hi,hfi,hdi⟩ := hf.source hsub
  obtain ⟨j,hj,hgj,hej⟩ := hg.source hsub
  have hdel := A.deleted hsub
  have hij : i ≠ j := by
    intro heq
    subst j
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have := (ho.feasible.valid _ hi).fixed_card (triangles_triple G)
    rw [ite_eq_left hc] at this
    exact hne (card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hfi _ hgj)
  have hde : d ≠ e := by
    rintro rfl
    exact hne (hf.same_input hg h.feasible hinj)
  refine ho.blocking_pair hi hj hij hdi hej hde hdel.1 (hdel.not_book hi) (hdel.not_book hj)
    A.packing A.gain (A.misses h hf (ne_of_mem_of_not_mem hg.base_core hd).symm)
    (A.swap.misses h hg (ne_of_mem_of_not_mem hf.base_core he).symm) ?_ hav
  intro x hx hm
  rcases A.outside hback hfree x hx hm with hh|hh|hh
  · exact .inl hh
  · exact .inr (.inl (hh.symm ▸ hfi))
  · exact .inr (.inr (hh.symm ▸ hgj))

end MergedRequests
end Tuza.ColorPlan


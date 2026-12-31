import Tuza.TwoBaseContacts

/-!
# Exposing a base contact and a spoke contact

An edge carrying a class tag lies outside the ordinary support even when
it is an unmarked block edge. The two class edges can be exposed while
keeping the requested closing and the ordinary spoke outside the core.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S T U : Finset (Sym2 V)}
  {e e' f g d r z l l' : Sym2 V}

/-- Every tagged edge lies outside the ordinary support. -/
theorem tag_out (h : IsFeasible (triangles G) F) (htag : C.Tag z l') :
    z ∉ occupied (F \ C.B) := by
  intro hm
  rcases htag with ⟨hn,_⟩|⟨b,hb,_,hzb⟩
  · exact hn (mem_union_left _ (in_old_support hm))
  obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hm
  exact disjoint_left.mp (C.rest_disjoint h hi hb) hzi hzb

/-- Simultaneously expose the two tagged edges. The second tag need not
come from a red edge, and the two edges of the single may coincide. -/
theorem expose_base_spoke (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (he' : e' ∈ S) (ht : T ∈ triangles G) (hu : U ∈ triangles G)
    (hT : T = {e,f,r}) (hU : U = {e',g,z}) (hf : C.Calls f d) (hr : C.Red r)
    (htag : C.Tag r l) (htag' : C.Tag z l') (hne : l ≠ l')
    (hg : g ∈ occupied (F \ C.B)) (hgn : g ∉ core (F \ C.B)) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      r ∉ occupied H ∧ z ∉ occupied H ∧ d ∉ core H ∧ g ∉ core H := by
  have ht' : {e,f,r} ∈ triangles G := hT ▸ ht
  have hsep (b) (hb : b ∈ C.B) (x) (hx : x ∈ ({d,g} : Finset (Sym2 V)))
      (hxz : x ∈ C.zone b) : r ∉ C.zone b ∧ z ∉ C.zone b := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨hf.block_misses h hs he hr ht' hb hxz ht' he (by simp) (by simp),
        hf.block_misses h hs he hr ht' hb hxz hu he' (by simp [hU]) (by simp [hU])⟩
    obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hg
    rw [zone,ite_eq_left hb] at hxz
    exact False.elim (disjoint_left.mp (C.rest_disjoint h.feasible hi hb) hgi hxz)
  have hfree (x) (hx : x ∈ ({d,g} : Finset (Sym2 V))) : x ∉ core (F \ C.B) := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact C.calls_free h.feasible hf
    · exact hgn
  obtain ⟨H,ho,hsub,hrH,hzH,hc,_⟩ := C.expose_two_classes h
    (C.tag_out h.feasible htag) (C.tag_out h.feasible htag') htag htag' hne
    (X := {d,g}) (lt_of_le_of_lt card_le_two (by decide)) hfree hsep
  exact ⟨H,ho,hsub,hrH,hzH,hc _ (by simp),hc _ (by simp)⟩

end Tuza.ColorPlan

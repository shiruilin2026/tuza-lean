import Tuza.Unused
import Tuza.LooseEdges

/-! # The block cases of Lemma 5.1 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)

include h hinj in
/-- Parts (2) with a block edge and (3) of Lemma 5.1. The third edge
can be any eligible edge, any ordinary spoke, or any block edge. -/
theorem block_exclusions {i : PageGroup (Sym2 V)}
    (hu : C.Eligible g) (hi : i ∈ C.B) (he : e ∈ C.zone i)
    (ht : {g,f,e} ∈ triangles G)
    (hf : C.Eligible f ∨ (f ∈ occupied (F \ C.B) ∧ f ∉ core (F \ C.B)) ∨
      ∃ j ∈ C.B, f ∈ C.zone j) : False := by
  rw [zone,ite_eq_left hi] at he
  rcases hf with hv|⟨hfo,hfn⟩|⟨j,hj,hfj⟩
  · exact C.omitted_pair_block h hinj hu hv hi he ht
  · have hfb : f ∉ bases (F \ C.B) := by
      intro hm
      obtain ⟨b,hb,hbf⟩ := mem_biUnion.mp hm
      exact hfn (mem_biUnion.mpr ⟨_,(mem_filter.mp hb).1,hbf⟩)
    exact C.omitted_nonbase_block h hinj hu (mem_sdiff.mpr ⟨hfo,hfb⟩) hi he ht
  · rw [zone,ite_eq_left hj] at hfj
    exact C.no_two_loose h (C.eligible_nonbase h hu) ht
      (k := C.extra j) (l := C.extra i) (.inr ⟨_,hj,rfl,hfj⟩) (.inr ⟨_,hi,rfl,he⟩)

end Tuza.ColorPlan

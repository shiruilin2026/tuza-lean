import Tuza.UnsharedBookTotal
import Tuza.RetainedBound

/-! # Paying all released bases together in a second comparison -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


def releasedEdges (C : ColorPlan G F) := C.release.biUnion fixedEdges

theorem released_mem (H : C.Calls f d) : f ∈ releasedEdges C := by
  obtain ⟨j,hj,hf,_⟩ := H
  exact mem_biUnion.mpr ⟨j,hj,hf⟩

theorem released_hit (ht : T ∈ C.baseTriangles e) : ∃ a ∈ releasedEdges C, a ∈ T := by
  obtain ⟨_,a,d,r,H,_,rfl⟩ := C.mem_baseTriangles.mp ht
  exact ⟨a,released_mem H,by simp⟩

include h

theorem released_blue_set (C : ColorPlan G F) : releasedEdges C ⊆ C.blue := by
  intro f hf
  obtain ⟨g,hg,hf⟩ := mem_biUnion.mp hf
  exact C.released_blue h.feasible hg (fixed_subset _ hf)

theorem released_card (C : ColorPlan G F) : (releasedEdges C).card ≤ C.release.card := by
  refine card_biUnion_le.trans ?_
  have hh (j) (hj : j ∈ C.release) : (fixedEdges j).card = 1 := by
    obtain ⟨hm,hc⟩ := mem_filter.mp (C.ordinary hj)
    have he := (h.feasible.valid _ (mem_sdiff.mp hm).1).fixed_card (triangles_triple G)
    rw [ite_eq_left hc] at he
    omega
  rw [sum_congr rfl hh]
  simp

end
end Tuza.ColorPlan.RegularIndex

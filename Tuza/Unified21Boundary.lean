import Tuza.Unified21Bills

/-! # Open G incidences after the simultaneous installation -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V]

theorem open_remainder21 (hu : i ∈ X.openClaims X.paidGZD19) :
    i ∈ X.remainder21 ∧ ¬Nonempty (X.MainG21 (X.entry i)) := by
  apply X.mem_mixed21.mp
  obtain ⟨hr,hn⟩ := mem_filter.mp (X.openClaims_after _ hu)
  exact mem_filter.mpr ⟨hr,fun h => hn (mem_union_left _ (mem_union_left _ h))⟩

include h in
theorem outside_main21 (hu : i ∈ X.openClaims X.paidGZD19)
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t)
    (he : (C.baseTriangles e).Nonempty) :
    ∃ T p, T ∉ X.mainGroup ∧
      (C.PriorityJoin (X.entry i) T f p r ∨ C.PriorityJoin (X.entry i) T g p r) ∧
      (T ∈ X.lateSites21 → p = X.labels21.long T) := by
  obtain ⟨hh,hn⟩ := X.open_remainder21 hu
  obtain ⟨T,p,ht,hj⟩ := (X.mixed_destinations h A J he).resolve_left hn
  have h' := (X.mem_remainder21.mp hh).1
  have B := A.growing21 h J
  have hm : X.entry i ∈ X.lateSites21 := mem_filter.mpr ⟨mem_image_of_mem _ h',e,r,B⟩
  have hl := (A.labels21 h (X.labels21.valid _ hm)).1
  refine ⟨T,p,ht,hj,fun hT => ?_⟩
  rcases hj with hj|hj
  · exact X.unpaired21 h hh B hj (hl ▸ A.ef.symm) hT
  exact X.unpaired21 h hh B hj (hl ▸ A.eg.symm) hT

end
end Tuza.ColorPlan.RegularIndex

import Tuza.DistinctBranches

/-! # The two candidate inputs at one target (§3.2) -/

namespace Tuza.ColorPlan.Branch
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Finset (Sym2 V)}
  {s₀ i : S} {p : S → Finset (Sym2 V)} {κ f r d : S → Sym2 V}
  {b : PageGroup (Sym2 V)} (A : C.Branch S s₀ p κ f r d)

include A

theorem partner_base (i : S) (hi : i ≠ s₀) : f i ∈ bases (F \ C.B) := by
  obtain ⟨g,hg,hf,_⟩ := A.calls _ hi
  exact mem_biUnion.mpr ⟨g,C.ordinary hg,hf⟩

/-- The paired inputs always belong to the same target zone. -/
theorem common_zone (h : IsFeasible (triangles G) F) (hb : b ∈ F)
    (hi : i ≠ s₀) (hdi : d i ∈ C.zone b) (j : S) (hj : j ≠ s₀) : d j ∈ C.zone b := by
  by_cases hij : i = j
  · exact hij ▸ hdi
  obtain ⟨c,hc,hic,hjc⟩ := (A.paired i hi j hj hij).1.target
  obtain rfl := zone_owner h hb (mem_filter.mp hc).1 hdi hic
  exact hjc

/-- At an ordinary target both inputs are spokes. -/
theorem common_target (h : IsFeasible (triangles G) F) (hb : b ∈ books (F \ C.B))
    (hi : i ≠ s₀) (hdi : d i ∈ support b) (j : S) (hj : j ≠ s₀) :
    d j ∈ support b ∧ d j ∉ fixedEdges b := by
  have hbo := (mem_filter.mp hb).1
  obtain ⟨hbF,hnb⟩ := mem_sdiff.mp hbo
  have hz : C.zone b = support b := by rw [zone,ite_eq_right hnb]
  refine ⟨?_,fun hm => C.calls_free h (A.calls j hj) (mem_biUnion.mpr ⟨b,hbo,hm⟩)⟩
  rw [← hz] at hdi ⊢
  exact A.common_zone h hbF hi hdi j hj

end Tuza.ColorPlan.Branch

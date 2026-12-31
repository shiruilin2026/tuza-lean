import Tuza.GlueBlocksLocal

/-! # Ordinary supplements and extended supports are computed component by component -/
namespace Tuza.Components
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D : GroupFamily (Sym2 V)} {I J g : PageGroup (Sym2 V)} {e : Sym2 V}
  (d : Decomposition (triangles G) D)
  (W : PageGroup (Sym2 V) → GroupFamily (Sym2 V))
  (hf : ∀ J ∈ D, IsFeasible (triangles (graphOf J)) (W J))

include d hf

theorem Decomposition.supplement_biUnion :
    supplement G (D.biUnion W) = D.biUnion fun J => supplement (graphOf J) (W J) := by
  ext e
  constructor
  · intro he
    obtain ⟨hc,hn⟩ := mem_sdiff.mp he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp hc
    obtain ⟨hg,hc⟩ := mem_filter.mp hg
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    rw [d.closings_eq hj ((hf J hj).valid g hg) hc] at heg
    refine mem_biUnion.mpr ⟨J,hj,mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hc⟩,heg⟩,?_⟩⟩
    intro he'
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he'
    exact hn (mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨J,hj,hi⟩,hei⟩)
  intro he
  obtain ⟨J,hj,he⟩ := mem_biUnion.mp he
  obtain ⟨hc,hn⟩ := mem_sdiff.mp he
  obtain ⟨g,hg,heg⟩ := mem_biUnion.mp hc
  obtain ⟨hg,hc⟩ := mem_filter.mp hg
  have hv := (hf J hj).valid g hg
  rw [← d.closings_eq hj hv hc] at heg
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨g,mem_filter.mpr ⟨mem_biUnion.mpr ⟨J,hj,hg⟩,hc⟩,heg⟩,?_⟩
  intro he'
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he'
  obtain ⟨I,hi',hi⟩ := mem_biUnion.mp hi
  have heq := d.edge_owner hi' hj
    (d.group_support hi' ((hf I hi').valid i hi) (fixed_subset _ hei))
    (d.closing_support hj hv hc heg)
  subst I
  exact hn (mem_biUnion.mpr ⟨i,hi,hei⟩)

theorem Decomposition.supplement_iff (hj : J ∈ D) (he : e ∈ support J) :
    e ∈ supplement G (D.biUnion W) ↔ e ∈ supplement (graphOf J) (W J) := by
  rw [d.supplement_biUnion W hf]
  refine ⟨?_,fun hm => mem_biUnion.mpr ⟨J,hj,hm⟩⟩
  intro hm
  obtain ⟨I,hi,he'⟩ := mem_biUnion.mp hm
  obtain ⟨g,hg,heg⟩ := mem_biUnion.mp (mem_sdiff.mp he').1
  obtain ⟨hg,hc⟩ := mem_filter.mp hg
  have hv := (hf I hi).valid g hg
  rw [← d.closings_eq hi hv hc] at heg
  obtain rfl := d.edge_owner hi hj (d.closing_support hi hv hc heg) he
  exact he'

theorem Decomposition.extended_biUnion :
    extended G (D.biUnion W) = D.biUnion fun J => extended (graphOf J) (W J) := by
  have hocc : occupied (D.biUnion W) = D.biUnion fun J => occupied (W J) := by
    ext e
    simp only [occupied,mem_biUnion]
    exact ⟨fun ⟨g,⟨J,hj,hg⟩,he⟩ => ⟨J,hj,g,hg,he⟩,
      fun ⟨J,hj,g,hg,he⟩ => ⟨g,⟨J,hj,hg⟩,he⟩⟩
  rw [extended,hocc,d.supplement_biUnion W hf]
  ext e
  simp only [mem_union,mem_biUnion,extended]
  grind

end Tuza.Components

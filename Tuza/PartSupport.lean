import Tuza.FourComponentsRoot

/-! # A support witness for a union of triangle components

The components can share vertices. Their occupied edges are disjoint,
so a union of local vertex witnesses meets enough distinct edges.
-/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

namespace Components
variable (F : PageGroup (Sym2 V) → GroupFamily (Sym2 V))
  (H : ∀ J ∈ parts (triangles G), IsOptimal (triangles (graphOf J)) (F J))
include H

theorem support_parts :
    supportRadius G ((parts (triangles G)).biUnion F) ≤
      ∑ J ∈ parts (triangles G), supportRadius (graphOf J) (F J) := by
  let A := parts (triangles G)
  have hd := decomposition (triangles G)
  choose! X hc ht using fun J hj => (H J hj).exists_supportRadius
  let E := fun J => incidentSupport (F J) (X J)
  have hs (J) (hj : J ∈ A) : E J ⊆ support J := by
    have h := (H J hj).feasible
    rw [component_triangles hj] at h
    intro e he
    obtain ⟨g,hg,he⟩ := mem_biUnion.mp (mem_filter.mp he).1
    obtain ⟨t,ht,he⟩ := mem_biUnion.mp he
    exact subset_support ((h.valid g hg).subset ht) he
  have hh : (A : Set (PageGroup (Sym2 V))).PairwiseDisjoint E := by
    intro i hi j hj hn
    exact (show Disjoint (support i) (support j) from hd.disjoint hi hj hn).mono
      (hs i hi) (hs j hj)
  have hu : A.biUnion E ⊆ incidentSupport (A.biUnion F) (A.biUnion X) := by
    intro e he
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp he
    obtain ⟨hocc,v,hv,he⟩ := mem_filter.mp h
    obtain ⟨g,hg,hm⟩ := mem_biUnion.mp hocc
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨g,mem_biUnion.mpr ⟨J,hj,hg⟩,hm⟩,
      v,mem_biUnion.mpr ⟨J,hj,hv⟩,he⟩
  have hb : packingNumber G ≤ 4 * (A.biUnion E).card := by
    rw [packingNumber,hd.nu_sum (triangles_triple G),card_biUnion hh,mul_sum]
    refine sum_le_sum fun J hj => ?_
    simpa only [packingNumber,component_triangles hj,E] using ht J hj
  refine (supportRadius_le (hb.trans (Nat.mul_le_mul_left _ (card_le_card hu)))).trans
    (card_biUnion_le.trans ?_)
  exact sum_le_sum fun J hj => (hc J hj).le

end Components
end
end Tuza

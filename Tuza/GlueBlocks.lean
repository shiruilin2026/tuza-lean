import Tuza.GlueBlocksInput

/-! # Gluing normalized families across disjoint triangle supports -/
namespace Tuza.Components
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D : GroupFamily (Sym2 V)}

theorem Decomposition.normal_biUnion (d : Decomposition (triangles G) D)
    (O B : PageGroup (Sym2 V) → GroupFamily (Sym2 V))
    (H : ∀ J ∈ D, NormalBlocks (graphOf J) (O J) (B J)) :
    NormalBlocks G (D.biUnion O) (D.biUnion B) := by
  let W := fun J => B J ∪ O J
  have hW : D.biUnion B ∪ D.biUnion O = D.biUnion W := by
    ext g
    simp only [W,mem_union,mem_biUnion]
    grind
  have hf (J) (hj : J ∈ D) : IsFeasible (triangles (graphOf J)) (W J) :=
    (H J hj).optimal.feasible
  have ho (J) (hj : J ∈ D) : IsFeasible (triangles (graphOf J)) (O J) :=
    (hf J hj).mono subset_union_right
  have hv {J g} (hj : J ∈ D) (hg : g ∈ B J) :=
    (hf J hj).valid g (mem_union_left _ hg)
  have hc {J g} (hj : J ∈ D) (hg : g ∈ B J) : g.card = 2 :=
    (mem_filter.mp (show g ∈ books (B J) by rwa [(H J hj).book])).2
  have hb {J g} (hj : J ∈ D) (hg : g ∈ B J) : blockSet G g = blockSet (graphOf J) g :=
    d.block_eq hj (hv hj hg) (hc hj hg)
  have hs {J g} (hj : J ∈ D) (hg : g ∈ B J) : blockSet G g ⊆ support J :=
    d.block_subset hj (hv hj hg) (hc hj hg)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hW]
    apply d.optimal_biUnion (triangles_triple G)
    intro J hj
    have h := (H J hj).optimal
    rw [d.recover hj] at h
    exact h
  · refine filter_eq_self.mpr fun g hg => ?_
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    exact hc hj hg
  · refine disjoint_left.mpr fun g hg ho' => ?_
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    obtain ⟨I,hi,hg'⟩ := mem_biUnion.mp ho'
    obtain ⟨e,he⟩ := (hv hj hg).support_nonempty (triangles_triple _)
    have hI := d.group_support hi ((ho I hi).valid _ hg') he
    have hIJ := d.edge_owner hi hj hI (d.group_support hj (hv hj hg) he)
    subst I
    exact disjoint_left.mp (H J hj).apart hg hg'
  · refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    obtain ⟨l,hl,hel⟩ := mem_biUnion.mp he'
    obtain ⟨I,hi,hl⟩ := mem_biUnion.mp hl
    have hI := d.group_support hi ((ho I hi).valid l hl) hel
    have heq := d.edge_owner hi hj hI (hs hj hg heg)
    subst I
    rw [hb hj hg] at heg
    exact disjoint_left.mp (H J hj).separate (mem_biUnion.mpr ⟨g,hg,heg⟩)
      (support_subset_occupied hl hel)
  · intro g hg l hl hne
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    obtain ⟨I,hi,hl⟩ := mem_biUnion.mp hl
    change Disjoint (blockSet G g) (blockSet G l)
    by_cases he : I = J
    · subst I
      rw [hb hj hg,hb hj hl]
      exact (H J hj).distinct hg hl hne
    exact (d.disjoint hj hi (Ne.symm he)).mono (hs hj hg) (hs hi hl)
  · intro g hg
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    rw [d.closings_eq hj (hv hj hg) (hc hj hg)]
    exact (H J hj).closing g hg
  · rw [hW,d.extended_biUnion W hf]
    ext e
    constructor
    · intro he
      obtain ⟨J,hj,he⟩ := mem_biUnion.mp he
      change e ∈ extended (graphOf J) (B J ∪ O J) at he
      rw [(H J hj).all_edges] at he
      rcases mem_union.mp he with he|he
      · obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
        rw [← hb hj hg] at heg
        exact mem_union_left _ (mem_biUnion.mpr ⟨g,mem_biUnion.mpr ⟨J,hj,hg⟩,heg⟩)
      obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
      exact mem_union_right _ (support_subset_occupied (mem_biUnion.mpr ⟨J,hj,hg⟩) heg)
    intro he
    rcases mem_union.mp he with he|he
    · obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
      obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
      refine mem_biUnion.mpr ⟨J,hj,?_⟩
      rw [hb hj hg] at heg
      rw [show W J = B J ∪ O J from rfl,(H J hj).all_edges]
      exact mem_union_left _ (mem_biUnion.mpr ⟨g,hg,heg⟩)
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
    refine mem_biUnion.mpr ⟨J,hj,?_⟩
    rw [show W J = B J ∪ O J from rfl,(H J hj).all_edges]
    exact mem_union_right _ (support_subset_occupied hg heg)
  intro g hg hmeet
  obtain ⟨J,hj,hg⟩ := mem_biUnion.mp hg
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hmeet
  have hm := (d.supplement_iff O ho hj (hs hj hg he)).mp he'
  rw [hb hj hg] at he
  obtain ⟨r,hr,hR⟩ := (H J hj).based g hg (not_disjoint_iff.mpr ⟨e,he,hm⟩)
  exact ⟨r,hr,(d.supplement_iff O ho hj (d.group_support hj (hv hj hg) (fixed_subset _ hr))).mpr hR⟩

theorem normal_parts (O B : PageGroup (Sym2 V) → GroupFamily (Sym2 V))
    (H : ∀ J ∈ parts (triangles G), NormalBlocks (graphOf J) (O J) (B J)) :
    NormalBlocks G ((parts (triangles G)).biUnion O) ((parts (triangles G)).biUnion B) :=
  (decomposition (triangles G)).normal_biUnion O B H

end Tuza.Components

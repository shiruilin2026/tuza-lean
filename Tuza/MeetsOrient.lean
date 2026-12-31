import Tuza.MeetsExchange

/-! # Reorienting blocks at a contact

The touched blocks omit contact edges. The other blocks can choose
their base away from a prescribed pair of requests, leaving each such
request either absent or on a spoke.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {T X : Finset (Sym2 V)} {r : Sym2 V}
  (C : ColorPlan G F)

theorem orient_tracked (h : IsOptimal (triangles G) F)
    (hlocal : ∀ i ∈ C.B, ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
      support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) T ∧
      Disjoint (fixedEdges j) X) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ C.B ⊆ F' ∧
      (∀ e ∈ T, e ∈ occupied F' → e ∈ occupied (F \ C.B)) ∧
      (∀ e ∈ X, e ∈ core F' → e ∈ core (F \ C.B)) ∧
      ∀ j ∈ F', j ∈ F \ C.B ∨ ∃ b ∈ C.B, support j ⊆ insert (C.extra b) (support b) := by
  let B := C.B
  let extra := C.extra
  have hB : B ⊆ books F := C.sub
  have hex : ∀ i ∈ B, extra i ∈ closings G i ∧ extra i ∉ occupied F := C.closes
  have hs : B ⊆ F := Subset.trans hB (filter_subset _ _)
  have h3 := triangles_triple G
  have hpair := h.feasible.blocks_disjoint hB hex C.injective
  let f (g : PageGroup (Sym2 V)) := if hg : g ∈ B then (hlocal g hg).choose else g
  have hf (g) (hg : g ∈ B) : ValidGroup (triangles G) (f g) ∧ (f g).card = 2 ∧
      support (f g) ⊆ insert (extra g) (support g) ∧ Disjoint (support (f g)) T ∧
      Disjoint (fixedEdges (f g)) X := by
    simpa [f, hg] using (hlocal g hg).choose_spec
  have hdis {i j} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
      Disjoint (support (f i)) (support (f j)) :=
    (hpair hi hj hne).mono (hf _ hi).2.2.1 (hf _ hj).2.2.1
  have hfij : Set.InjOn f ↑B := by
    intro i hi j hj heq
    by_contra hne
    obtain ⟨e, he⟩ := (hf i hi).1.support_nonempty h3
    exact disjoint_left.mp (hdis hi hj hne) he (heq ▸ he)
  have hnew : IsFeasible (triangles G) (B.image f) := by
    constructor
    · intro i hi
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
      exact (hf g hg).1
    · intro i hi j hj hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
      exact hdis ha hb (fun he => hne (congrArg f he))
  have hdrest : Disjoint (occupied (B.image f)) (occupied (F \ B)) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    refine Disjoint.mono_left (hf g hg).2.2.1 (disjoint_insert_left.mpr ⟨?_, ?_⟩)
    · intro hx
      obtain ⟨j, hj, he⟩ := mem_biUnion.mp hx
      exact (hex g hg).2 (support_subset_occupied (mem_sdiff.mp hj).1 he)
    · exact (h.feasible.disjoint_parts hs).mono_left (support_subset_occupied hg)
  have hb : books B = B := filter_eq_self.mpr fun _ hg => (mem_filter.mp (hB hg)).2
  have hb' : books (B.image f) = B.image f := by
    refine filter_eq_self.mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    exact (hf g hg).2.1
  have hc := card_image_of_injOn hfij
  have hscore : score (B.image f) = score B := by
    rw [score, score, hb', hb, hc]
  have hopt := h.exchange_optimal h3 hs hnew hdrest hscore hc
  refine ⟨_,hopt,subset_union_right,?_,?_,?_⟩
  · intro e he hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
      exact False.elim (disjoint_left.mp (hf _ hg).2.2.2.1 hei he)
    · exact mem_biUnion.mpr ⟨i,hi,hei⟩
  · intro e he hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
      exact False.elim (disjoint_left.mp (hf _ hg).2.2.2.2 hei he)
    · exact mem_biUnion.mpr ⟨i,hi,hei⟩

  · intro j hj
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hj
      exact .inr ⟨g,hg,(hf _ hg).2.2.1⟩
    · exact .inl hj

theorem orient_requests (h : IsOptimal (triangles G) F)
    (hlocal : ∀ i ∈ C.B, ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
      support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) T ∧
      Disjoint (fixedEdges j) X) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ C.B ⊆ F' ∧
      (∀ e ∈ T, e ∈ occupied F' → e ∈ occupied (F \ C.B)) ∧
      (∀ e ∈ X, e ∈ core F' → e ∈ core (F \ C.B)) := by
  obtain ⟨H,ho,hsub,hback,hcore,_⟩ := C.orient_tracked h hlocal
  exact ⟨H,ho,hsub,hback,hcore⟩

/-- Expose the red edge and ensure all requests are outside the core. -/
theorem expose_requests (h : IsOptimal (triangles G) F)
    (ht : T ∈ triangles G) (hn : C.Nonface T) (hr : r ∈ T)
    (hro : r ∉ occupied (F \ C.B)) (hc : X.card ≤ 2)
    (hx : ∀ d ∈ X, d ∉ core (F \ C.B) ∧ ∃ g ∈ books (F \ C.B),
      d ∈ closings G g ∧ ∃ e ∈ T, e ∈ fixedEdges g) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ C.B ⊆ F' ∧
      r ∉ occupied F' ∧ Disjoint X (core F') := by
  have hlocal (i) (hi : i ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) T ∧
        Disjoint (fixedEdges j) X := by
    obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
    have hv := h.feasible.valid i hiF
    have he := (C.closes i hi).1
    by_cases hdis : Disjoint T (insert (C.extra i) (support i))
    · have hns : ¬insert (C.extra i) (support i) ⊆ X := by
        intro hs
        have := card_le_card hs
        rw [hv.block_size hic he] at this
        omega
      obtain ⟨a,ha,han⟩ := not_subset.mp hns
      obtain ⟨j,k,hj,hjc,_,heq,haj⟩ := hv.orient_base hic he ha
      have hs : support j ⊆ insert (C.extra i) (support i) := by
        rw [← heq]
        exact subset_insert _ _
      refine ⟨j,hj,hjc,hs,hdis.symm.mono_left hs,disjoint_left.mpr fun d hd hdx => ?_⟩
      have hcard := hj.fixed_card (triangles_triple G)
      rw [ite_eq_left hjc] at hcard
      exact han (card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) d hd a haj ▸ hdx)
    · obtain ⟨a,ha,ha'⟩ := not_subset.mp (hn i hi)
      obtain ⟨j,hj,hjc,hs,hd⟩ := hv.orient_away hic he ht ha ha'
      refine ⟨j,hj,hjc,hs,hd,disjoint_left.mpr fun d hdf hdx => ?_⟩
      obtain ⟨_,g,hg,hdg,e,het,hge⟩ := hx d hdx
      obtain ⟨hgO,hgc⟩ := mem_filter.mp hg
      have hvg := h.feasible.valid g (mem_sdiff.mp hgO).1
      exact hdis (hvg.target_miss hgc hge hdg ht het hv hic he (hs (fixed_subset _ hdf))
        (C.rest_disjoint h.feasible hgO hi))
  obtain ⟨F',ho,hs,ho',hc'⟩ := C.orient_requests h hlocal
  exact ⟨F',ho,hs,fun hm => hro (ho' _ hr hm),disjoint_left.mpr fun d hd hm =>
    (hx _ hd).1 (hc' d hd hm)⟩

end Tuza.ColorPlan

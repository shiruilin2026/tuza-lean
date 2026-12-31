import Tuza.BaseBlocked

/-! # The input is already used by a witness (§5.1)

Any designated witness on a spoke can move from Q to P. Retain an
original page of the source, so its base can be used by a partner.
The additional witness earns exactly the allowance for this adjustment.
No assumption on the position of the other spoke uses is required.
-/
namespace Tuza
open Finset
variable {E : Type*} [DecidableEq E] {H P Q : Finset (Finset E)}
  {F D : GroupFamily E} {U : PageGroup E} {f d : E} {t : Finset E}

/-- Retain one page of a source and avoid a spoke, either in that
source or elsewhere. The original base becomes an edge of a single. -/
theorem IsFeasible.cut_source (h : IsFeasible H F) (h3 : TripleSystem H)
    (hu : U ∈ books F) (hf : f ∈ fixedEdges U) (hd : d ∉ core F) :
    ∃ A, IsFeasible H A ∧ occupied A ⊆ occupied F \ {d} ∧ bases A ⊆ bases F ∧
      f ∉ bases A ∧ score F ≤ score A + 2 ∧ A.card = F.card := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  obtain ⟨u,hu,hdu⟩ := h.avoid_noncore hd U hm
  have hv : ValidGroup H {u} := .inl ⟨u,(h.valid _ hm).subset hu,rfl⟩
  have hav : Avoidable (F \ {U}) {d} := fun g hg =>
    h.avoid_noncore hd g (mem_sdiff.mp hg).1
  obtain ⟨B,hb,hbo,hbb,hsb,hcb⟩ := (h.mono sdiff_subset).trim_avoiding h3 hav
  have hdis := h.disjoint_rest hm
  have hsep : Disjoint (occupied {{u}}) (occupied B) := by
    rw [occupied_singleton,support_singleton]
    exact hdis.mono (subset_support hu) (Subset.trans hbo sdiff_subset)
  have hsep' := hv.feasible.disjoint_of_occupied h3 hsep
  have hbsub : bases ({{u}} ∪ B) ⊆ bases (F \ {U}) := by
    intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    rcases mem_union.mp hg with hg|hg
    · obtain rfl := mem_singleton.mp hg
      simp at hgc
    · exact hbb (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩)
  refine ⟨_,hv.feasible.union hb hsep,?_,?_,?_,?_,?_⟩
  · rw [occupied_union,occupied_singleton,support_singleton]
    refine union_subset (fun e he => mem_sdiff.mpr ⟨support_subset_occupied hm (subset_support hu he),
      disjoint_right.mp hdu he⟩) ?_
    exact Subset.trans hbo (sdiff_subset_sdiff (occupied_mono sdiff_subset) (Subset.refl _))
  · intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp (hbsub he)
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨(mem_sdiff.mp hg).1,hgc⟩,heg⟩
  · intro he
    obtain ⟨g,hg,hfg⟩ := mem_biUnion.mp (hbsub he)
    exact disjoint_left.mp hdis (fixed_subset _ hf)
      (support_subset_occupied (mem_filter.mp hg).1 (fixed_subset _ hfg))
  · rw [score_union hsep',score_single]
    have hle : ({d} ∩ occupied (F \ {U})).card ≤ 1 :=
      (card_le_card inter_subset_left).trans (card_singleton _).le
    have he := score_union (show Disjoint ({U} : GroupFamily _) (F \ {U}) from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hm),score_unit,ite_eq_left hc] at he
    omega
  · rw [card_union_of_disjoint hsep',hcb,add_comm]
    simpa using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hm)

/-- An occupied edge in a partner witness is its only occupied edge. -/
theorem HasPartner.only_edge (h : HasPartner F t) (hdt : d ∈ t)
    (hdo : d ∈ occupied F) : ∀ e ∈ t, e ∈ occupied F → e = d := by
  obtain ⟨g,hg,huse,hrest⟩ := h
  have hhit (e) (he : e ∈ t) (heo : e ∈ occupied F) : e ∈ t ∩ support g := by
    obtain ⟨j,hj,hej⟩ := mem_biUnion.mp heo
    have hg' : j = g := by_contra fun hn => disjoint_left.mp (hrest j hj hn) he hej
    exact mem_inter.mpr ⟨he,hg' ▸ hej⟩
  exact fun e he heo => card_le_one.mp huse.1.le _ (hhit e he heo) _ (hhit d hdt hdo)

/-- Attach the base witness to a retained page and allow one other
noncore edge in the inserted packing. No rotation is needed. -/
theorem IsOptimal.base_batch_direct (h : IsOptimal H F) (h3 : TripleSystem H)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D) (hd : d ∉ core F)
    (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U ∨ e = d)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 4 ≤ 3 * P.card + Q.card)
    (htie : P.card ≤ D.card ∨ score D + 4 < 3 * P.card + Q.card) : False := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  have hu' : U ∈ books (F \ D) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hun⟩,hc⟩
  have hd' : d ∉ core (F \ D) := by
    intro he
    obtain ⟨g,hg,hdg⟩ := mem_biUnion.mp he
    exact hd (mem_biUnion.mpr ⟨g,(mem_sdiff.mp hg).1,hdg⟩)
  have hsize := (h.feasible.valid _ hm).fixed_card h3
  rw [ite_eq_left hc] at hsize
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (fixedEdges U).card by omega)
  obtain ⟨A,ha,hos,hb,hf',hcost,hcard⟩ :=
    (h.feasible.mono sdiff_subset).cut_source h3 hu' hf hd'
  refine h.batch_one_edge h3 hD hp hq hpq ha hcost hcard.le ?_ hf' ?_ (by omega) (by omega)
  · intro e he hea
    obtain ⟨her,hn⟩ := mem_sdiff.mp (hos hea)
    have heu := ((ho _ he (occupied_mono sdiff_subset her)).resolve_left
      (fun hm => disjoint_left.mp (h.feasible.disjoint_parts hD) hm her)).resolve_right
      (fun hh => hn (mem_singleton.mpr hh))
    exact card_le_one.mp (by omega : (fixedEdges U).card ≤ 1) _ heu _ hf
  · exact fun t ht => (hpartner _ ht).restrict_or_free ha (Subset.trans hos sdiff_subset) hb

/-- If a partner witness already uses the input as a spoke, count that
witness among the new singles. This also applies to any witness spoke. -/
theorem IsOptimal.base_batch_overlap (h : IsOptimal H F) (h3 : TripleSystem H)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D)
    (hd : d ∉ core F) (hdo : d ∈ occupied (F \ D)) (hdq : d ∈ Q.biUnion id)
    (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 2 ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + 2 < 3 * P.card + Q.card) : False := by
  obtain ⟨t,ht,hdt⟩ := mem_biUnion.mp hdq
  have htp := (disjoint_biUnion_right _ _ _).mp hpq t ht
  have ht' : t ∉ P := fun he =>
    disjoint_right.mp htp hdt (mem_biUnion.mpr ⟨t,he,hdt⟩)
  have hp' := hp.insert (hq.1 ht) ((disjoint_biUnion_right _ _ _).mp htp.symm)
  have hq' := hq.restrictTo (show Q.erase t ⊆ Q from erase_subset _ _)
  have hqt : Disjoint t ((Q.erase t).biUnion id) := by
    refine (disjoint_biUnion_right _ _ _).mpr fun u hu => ?_
    exact hq.2 ht (mem_erase.mp hu).2 (Ne.symm (mem_erase.mp hu).1)
  have hpq' : Disjoint ((insert t P).biUnion id) ((Q.erase t).biUnion id) := by
    rw [biUnion_insert]
    exact disjoint_union_left.mpr ⟨hqt,hpq.mono_right
      (biUnion_subset_biUnion_of_subset_left id (erase_subset _ _))⟩
  have hpos := card_pos.mpr (show Q.Nonempty from ⟨_,ht⟩)
  refine h.base_batch_direct h3 hD hu hun hd hp' hq' hpq' ?_
    (fun u hu' => hpartner _ (mem_erase.mp hu').2) ?_ ?_
  · intro e he heo
    rw [biUnion_insert] at he
    rcases mem_union.mp he with he|he
    · obtain ⟨j,hj,hej⟩ := mem_biUnion.mp heo
      by_cases hdj : j ∈ D
      · exact .inl (support_subset_occupied hdj hej)
      exact .inr (.inr ((hpartner t ht).only_edge hdt hdo e he
        (support_subset_occupied (mem_sdiff.mpr ⟨hj,hdj⟩) hej)))
    · exact (ho _ he heo).imp_right Or.inl
  · rw [card_insert_of_notMem ht',card_erase_of_mem ht]
    omega
  · rw [card_insert_of_notMem ht',card_erase_of_mem ht]
    omega

namespace IsOptimal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F D : GroupFamily (Sym2 V)} {P Q : Finset (Finset (Sym2 V))}
  {U : PageGroup (Sym2 V)} {d w : Sym2 V}

omit [DecidableEq V] [Fintype V] in
private theorem score_singles (hs : ∀ j ∈ D, j.card = 1) :
    score D = 3 * D.card := by
  have he : books D = ∅ := filter_eq_empty_iff.mpr fun j hj => by simp [hs _ hj]
  simp [score,he]

/-- Three omitted edges, the central triangle and the base witness in
P and the five ordinary witnesses in Q. The input can coincide with
a witness spoke provided it is still occupied outside D. -/
theorem six_base_batch (h : IsOptimal (triangles G) F)
    (hD : D ⊆ F) (hs : ∀ j ∈ D, j.card = 1) (hD3 : D.card = 3)
    (hu : U ∈ books F) (hun : U ∉ D) (hd : d ∈ closings G U)
    (hdc : d ∉ core F) (hdp : d ∉ P.biUnion id)
    (hdq : d ∈ Q.biUnion id → d ∈ occupied (F \ D))
    (hp : IsPacking (triangles G) P) (hp2 : P.card = 2)
    (hq : IsPacking (triangles G) Q) (hq5 : Q.card = 5)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t) : False := by
  have hscore := score_singles hs
  by_cases hm : d ∈ Q.biUnion id
  · exact h.base_batch_overlap (triangles_triple G) hD hu hun hdc (hdq hm) hm
      hp hq hpq ho hpartner (by omega) (by omega)
  · exact h.base_batch hD hu hun hd hdc hp hq hpq hdp hm ho hpartner (by omega) (by omega)

/-- Two omitted edges and one spoke, with the central triangle and
the base witness in P and the other three witnesses in Q. -/
theorem four_base_batch (h : IsOptimal (triangles G) F)
    (hD : D ⊆ F) (hs : ∀ j ∈ D, j.card = 1) (hD2 : D.card = 2)
    (hu : U ∈ books F) (hun : U ∉ D) (hd : d ∈ closings G U)
    (hdc : d ∉ core F) (hwc : w ∉ core F)
    (hdp : d ∉ P.biUnion id) (hdq : d ∉ Q.biUnion id)
    (hp : IsPacking (triangles G) P) (hp2 : P.card = 2)
    (hq : IsPacking (triangles G) Q) (hq3 : Q.card = 3)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U ∨ e = w)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t) : False := by
  have hscore := score_singles hs
  exact h.base_batch_noncore hD hu hun hd hdc hwc hp hq hpq hdp hdq ho hpartner
    (by omega) (by omega)

end IsOptimal
end Tuza

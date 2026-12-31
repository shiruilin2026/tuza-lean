import Tuza.BaseOverlap

/-! # The source also supplies the central spoke (§5)

Keep a single page of the source avoiding the spoke and use its base
as a partner. The input is irrelevant in this case.
-/

namespace Tuza
open Finset
variable {E : Type*} [DecidableEq E] {H P Q : Finset (Finset E)} {F D : GroupFamily E}
    {U : PageGroup E} {w f : E}

theorem IsFeasible.cut_one_book (h : IsFeasible H F) (h3 : TripleSystem H)
    (hu : U ∈ books F) (hf : f ∈ fixedEdges U) (hw : w ∈ support U) (hn : w ∉ core F) :
    ∃ A, IsFeasible H A ∧ occupied A ⊆ occupied F \ {w} ∧ bases A ⊆ bases F ∧
      f ∉ bases A ∧ score F ≤ score A + 1 ∧ A.card = F.card := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  obtain ⟨u,hu,hdu⟩ := h.avoid_noncore hn U hm
  have hv : ValidGroup H {u} := .inl ⟨u,(h.valid _ hm).subset hu,rfl⟩
  have hb := h.mono (show F \ {U} ⊆ F from sdiff_subset)
  have hdis := h.disjoint_rest hm
  have hsep : Disjoint (occupied {{u}}) (occupied (F \ {U})) := by
    rw [occupied_singleton,support_singleton]
    exact hdis.mono_left (subset_support hu)
  have hsep' := hv.feasible.disjoint_of_occupied h3 hsep
  have hbsub : bases ({{u}} ∪ (F \ {U})) ⊆ bases (F \ {U}) := by
    intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    rcases mem_union.mp hg with hg|hg
    · obtain rfl := mem_singleton.mp hg
      simp at hgc
    · exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩
  refine ⟨_,hv.feasible.union hb hsep,?_,?_,?_,?_,?_⟩
  · rw [occupied_union,occupied_singleton,support_singleton]
    refine union_subset (fun e he => mem_sdiff.mpr ⟨
      support_subset_occupied hm (subset_support hu he),
      disjoint_right.mp hdu he⟩) ?_
    intro e he
    exact mem_sdiff.mpr ⟨occupied_mono sdiff_subset he,fun hh =>
      disjoint_left.mp hdis hw (mem_singleton.mp hh ▸ he)⟩
  · intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp (hbsub he)
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨(mem_sdiff.mp hg).1,hgc⟩,heg⟩
  · intro he
    obtain ⟨g,hg,hfg⟩ := mem_biUnion.mp (hbsub he)
    exact disjoint_left.mp hdis (fixed_subset _ hf)
      (support_subset_occupied (mem_filter.mp hg).1 (fixed_subset _ hfg))
  · have he := score_union (show Disjoint ({U} : GroupFamily E) (F \ {U}) from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hm),score_unit,ite_eq_left hc] at he
    rw [score_union hsep',score_single]
    omega
  · rw [card_union_of_disjoint hsep',add_comm]
    simpa using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hm)

theorem IsOptimal.batch_source_spoke (h : IsOptimal H F) (h3 : TripleSystem H)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D) (hw : w ∈ support U) (hn : w ∉ core F)
    (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U ∨ e = w)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 3 ≤ 3 * P.card + Q.card)
    (htie : P.card ≤ D.card ∨ score D + 3 < 3 * P.card + Q.card) : False := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  have hu' : U ∈ books (F \ D) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hun⟩,hc⟩
  have hn' : w ∉ core (F \ D) := by
    intro he
    obtain ⟨g,hg,hdg⟩ := mem_biUnion.mp he
    exact hn (mem_biUnion.mpr ⟨g,(mem_sdiff.mp hg).1,hdg⟩)
  have hsize := (h.feasible.valid _ hm).fixed_card h3
  rw [ite_eq_left hc] at hsize
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (fixedEdges U).card by omega)
  obtain ⟨A,ha,hos,hb,hf',hcost,hcard⟩ :=
    (h.feasible.mono sdiff_subset).cut_one_book h3 hu' hf hw hn'
  refine h.batch_one_edge h3 hD hp hq hpq ha hcost hcard.le ?_ hf' ?_ (by omega) (by omega)
  · intro e he hea
    obtain ⟨her,hne⟩ := mem_sdiff.mp (hos hea)
    have heu := ((ho _ he (occupied_mono sdiff_subset her)).resolve_left
      (fun hm => disjoint_left.mp (h.feasible.disjoint_parts hD) hm her)).resolve_right
      (fun hh => hne (mem_singleton.mpr hh))
    exact card_le_one.mp (by omega : (fixedEdges U).card ≤ 1) _ heu _ hf
  · exact fun t ht => (hpartner _ ht).restrict_or_free ha (Subset.trans hos sdiff_subset) hb

end Tuza

import Tuza.ManyPartners

/-! # Batch exchange with one requested base (§5.1)

Rotate the source book and retain a page at every group touched by
the requests. The closing is the only possible new base. In particular
a witness on a spoke of the source can still use the rotated source
as a partner, unless it has become free.
-/
namespace Tuza
open Finset

section General

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F A : GroupFamily E} {t : Finset E} {d : E}

/-- A new occupied edge and base outside the witness are harmless. -/
theorem HasPartner.restrict_away (ht : HasPartner F t) (hd : d ∉ t)
    (ha : IsFeasible H A) (ho : occupied A ⊆ insert d (occupied F))
    (hb : bases A ⊆ insert d (bases F)) :
    Disjoint t (occupied A) ∨ HasPartner A t := by
  obtain ⟨g,hg,⟨hc,hmiss⟩,hother⟩ := ht
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have het : e ∈ t :=
    (mem_inter.mp (show e ∈ t ∩ support g by rw [he]; simp)).1
  refine ha.free_or_partner (f := e) ?_ ?_
  · intro a hat hao
    have hm := (mem_insert.mp (ho hao)).resolve_left (fun heq => hd (heq ▸ hat))
    obtain ⟨j,hj,haj⟩ := mem_biUnion.mp hm
    have hje : j = g := by_contra fun hn => disjoint_left.mp (hother j hj hn) hat haj
    subst j
    exact mem_singleton.mp (he ▸ mem_inter.mpr ⟨hat,haj⟩)
  · intro hbase
    have hm := (mem_insert.mp (hb hbase)).resolve_left (fun heq => hd (heq ▸ het))
    obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hm
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    have hje : j = g := by_contra fun hn =>
      disjoint_left.mp (hother j hj hn) het (fixed_subset j hej)
    subst j
    obtain ⟨u,hu,hdis⟩ := hmiss hjc
    exact disjoint_left.mp hdis het ((mem_fixed_iff.mp hej).2 _ hu)

end General

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F D : GroupFamily (Sym2 V)} {P Q : Finset (Finset (Sym2 V))}
  {U : PageGroup (Sym2 V)} {d w : Sym2 V} {X : Finset (Sym2 V)}

/-- Turn a book and free other requested edges, including up to one
spoke of that book. The number of groups is preserved. -/
theorem IsFeasible.turn_batch (h : IsFeasible (triangles G) F) (hu : U ∈ books F)
    (hd : d ∈ closings G U) (hdx : d ∉ X) (hux : (X ∩ support U).card ≤ 1)
    (havoid : Avoidable (F \ {U}) (insert d X)) :
    ∃ A, IsFeasible (triangles G) A ∧ occupied A ⊆ insert d (occupied F) ∧
      Disjoint (occupied A) (fixedEdges U ∪ X) ∧ bases A ⊆ insert d (bases F) ∧
      score F ≤ score A + 1 + X.card ∧ A.card = F.card := by
  have h3 := triangles_triple G
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  obtain ⟨j,hj,hscore,hbase,hsub,hfree⟩ := (h.valid _ hm).turn hc hd
  have hs : X ∩ support j ⊆ X ∩ support U := by
    intro e he
    obtain ⟨hex,hej⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨hex,(mem_insert.mp (hsub hej)).resolve_left (fun heq => hdx (heq ▸ hex))⟩
  have hjav : Avoidable {j} X := by
    intro g hg
    obtain rfl := mem_singleton.mp hg
    by_cases hdis : Disjoint X (support g)
    · obtain ⟨u,hu⟩ := hj.nonempty
      exact ⟨u,hu,hdis.mono_right (subset_support hu)⟩
    obtain ⟨e,hex,hej⟩ := not_disjoint_iff.mp hdis
    have hnf : e ∉ fixedEdges g := by
      rw [hbase,mem_singleton]
      exact fun heq => hdx (heq ▸ hex)
    have hpage : ∃ u ∈ g, e ∉ u := by
      by_contra! hh
      exact hnf (mem_fixed_iff.mpr ⟨hej,hh⟩)
    obtain ⟨u,hu,hue⟩ := hpage
    refine ⟨_,hu,disjoint_left.mpr fun a ha hau => ?_⟩
    have hae := card_le_one.mp hux _ (hs (mem_inter.mpr ⟨ha,subset_support hu hau⟩))
      _ (hs (mem_inter.mpr ⟨hex,hej⟩))
    exact hue (hae ▸ hau)
  obtain ⟨A,ha,hao,hab,hsa,hca⟩ := hj.feasible.trim_avoiding h3 hjav
  rw [occupied_singleton] at hao hsa
  obtain ⟨B,hb,hbo,hbb,hsb,hcb⟩ :=
    (h.mono (show F \ {U} ⊆ F from sdiff_subset)).trim_avoiding h3 havoid
  have hor := h.disjoint_rest hm
  have hdis : Disjoint (occupied A) (occupied B) := by
    refine Disjoint.mono (Subset.trans (Subset.trans hao sdiff_subset) hsub) hbo ?_
    exact disjoint_insert_left.mpr ⟨fun he => (mem_sdiff.mp he).2 (mem_insert_self _ _),
      hor.mono_right sdiff_subset⟩
  have hd' := ha.disjoint_of_occupied h3 hdis
  refine ⟨_,ha.union hb hdis,?_,?_,?_,?_,?_⟩
  · rw [occupied_union]
    refine union_subset (Subset.trans (Subset.trans (Subset.trans hao sdiff_subset) hsub)
      (insert_subset_insert _ (support_subset_occupied hm))) ?_
    exact Subset.trans (Subset.trans hbo sdiff_subset)
      (Subset.trans (occupied_mono sdiff_subset) (subset_insert _ _))
  · rw [occupied_union]
    refine disjoint_union_left.mpr ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro e he
      obtain ⟨he',hn⟩ := mem_sdiff.mp (hao he)
      exact fun he => (mem_union.mp he).elim (disjoint_left.mp hfree he') hn
    · intro e he
      obtain ⟨he',hn⟩ := mem_sdiff.mp (hbo he)
      exact fun he => (mem_union.mp he).elim
        (fun hf => disjoint_right.mp hor he' (fixed_subset _ hf)) (fun hx => hn (mem_insert_of_mem hx))
  · intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨k,hk,hek⟩ := mem_biUnion.mp (hab (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩))
      obtain rfl := mem_singleton.mp (mem_filter.mp hk).1
      exact mem_insert.mpr (.inl (mem_singleton.mp (hbase ▸ hek)))
    · obtain ⟨k,hk,hek⟩ := mem_biUnion.mp (hbb (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩))
      obtain ⟨hk,hkc⟩ := mem_filter.mp hk
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨(mem_sdiff.mp hk).1,hkc⟩,hek⟩)
  · have hxs := hor.mono (Subset.trans hs inter_subset_right)
      (show insert d X ∩ occupied (F \ {U}) ⊆ occupied (F \ {U}) from inter_subset_right)
    have hbill := card_le_card (union_subset
      (show X ∩ support j ⊆ insert d X from Subset.trans inter_subset_left (subset_insert _ _))
      (show insert d X ∩ occupied (F \ {U}) ⊆ insert d X from inter_subset_left))
    rw [card_union_of_disjoint hxs,card_insert_of_notMem hdx] at hbill
    have he := score_union (show Disjoint ({U} : GroupFamily _) (F \ {U}) from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hm)] at he
    rw [score_union hd']
    omega
  · rw [card_union_of_disjoint hd',hca,hcb,add_comm]
    simpa using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hm)
/-- Batch insertion with a base witness among P and arbitrary repeated
partners among Q. A rotation costs at most one, in addition to X. -/
theorem IsOptimal.base_batch_avoidable (h : IsOptimal (triangles G) F)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D)
    (hd : d ∈ closings G U) (hdx : d ∉ X) (hux : (X ∩ support U).card ≤ 1)
    (havoid : Avoidable (F \ insert U D) (insert d X))
    (hp : IsPacking (triangles G) P) (hq : IsPacking (triangles G) Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hdp : d ∉ P.biUnion id) (hdq : d ∉ Q.biUnion id)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U ∨ e ∈ X)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 1 + X.card ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + 1 + X.card < 3 * P.card + Q.card) : False := by
  have h3 := triangles_triple G
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  have hu' : U ∈ books (F \ D) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hun⟩,hc⟩
  have heq : (F \ D) \ {U} = F \ insert U D := by ext; simp; tauto
  rw [← heq] at havoid
  obtain ⟨A,ha,hos,hfree,hb,hcost,hcard⟩ :=
    (h.feasible.mono sdiff_subset).turn_batch hu' hd hdx hux havoid
  obtain ⟨L,hL,hsub,hgain,hsize⟩ := partner_gain_or_free h3 ha hq fun t ht =>
    (hpartner _ ht).restrict_away (fun hm => hdq (mem_biUnion.mpr ⟨t,ht,hm⟩)) ha hos hb
  have hsep : Disjoint (P.biUnion id) (occupied A) := by
    refine disjoint_left.mpr fun e he hea => ?_
    have her := (mem_insert.mp (hos hea)).resolve_left (fun heq => hdp (heq ▸ he))
    exact (ho _ he (occupied_mono sdiff_subset her)).elim
      (fun hm => disjoint_left.mp (h.feasible.disjoint_parts hD) hm her)
      (fun hm => disjoint_left.mp hfree hea (mem_union.mpr hm))
  have hdis : Disjoint (occupied (allSingles P)) (occupied L) := by
    rw [occupied_allSingles]
    exact (disjoint_union_right.mpr ⟨hsep,hpq⟩).mono_right hsub
  have hnew := hp.feasible.union hL hdis
  have hsc := score_union (hp.feasible.disjoint_of_occupied h3 hdis)
  rw [score_allSingles] at hsc
  have hold := score_union (show Disjoint D (F \ D) from disjoint_sdiff)
  rw [union_sdiff_of_subset hD] at hold
  have hm := h.maximal hnew
  have hmin := h.fewest hnew (by omega)
  have hle := hsize (by omega)
  have hc := card_sdiff_add_card_eq_card hD
  rw [card_union_of_disjoint (hp.feasible.disjoint_of_occupied h3 hdis),allSingles,
      card_image_of_injective _ singleton_injective] at hmin
  omega

/-- One base witness and no extra spoke. Neither P nor Q uses the input. -/
theorem IsOptimal.base_batch (h : IsOptimal (triangles G) F)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D)
    (hd : d ∈ closings G U) (hdc : d ∉ core F)
    (hp : IsPacking (triangles G) P) (hq : IsPacking (triangles G) Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hdp : d ∉ P.biUnion id) (hdq : d ∉ Q.biUnion id)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 1 ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + 1 < 3 * P.card + Q.card) : False := by
  refine h.base_batch_avoidable (X := ∅) hD hu hun hd (by simp) (by simp) ?_
    hp hq hpq hdp hdq ?_ hpartner (by simpa using hpay) (by simpa using htie)
  · exact fun g hg => h.feasible.avoid_noncore hdc g (mem_sdiff.mp hg).1
  · simpa using ho

/-- One base witness, and one spoke in P. The spoke may be in the
source itself or in any group that can avoid it together with the input. -/
theorem IsOptimal.base_batch_spoke (h : IsOptimal (triangles G) F)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D)
    (hd : d ∈ closings G U) (hdc : d ∉ core F)
    (hav : w ∈ support U ∨ Avoidable (F \ insert U D) {w,d})
    (hp : IsPacking (triangles G) P) (hq : IsPacking (triangles G) Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hdp : d ∉ P.biUnion id) (hdq : d ∉ Q.biUnion id)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U ∨ e = w)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 2 ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + 2 < 3 * P.card + Q.card) : False := by
  by_cases heq : d = w
  · refine h.base_batch hD hu hun hd hdc hp hq hpq hdp hdq ?_ hpartner (by omega) (by omega)
    intro e he hm
    exact (ho e he hm).imp_right fun h => h.resolve_right fun hh => hdp ((hh.trans heq.symm) ▸ he)
  refine h.base_batch_avoidable (X := {w}) hD hu hun hd (by simpa using heq)
    ((card_le_card inter_subset_left).trans (card_singleton _).le) ?_
    hp hq hpq hdp hdq (by simpa using ho) hpartner ?_ ?_
  · rcases hav with hw|hav
    · intro g hg
      obtain ⟨hg,hgn⟩ := mem_sdiff.mp hg
      obtain ⟨u,hu',hdis⟩ := h.feasible.avoid_noncore hdc g hg
      have hne : U ≠ g := fun hh => hgn (hh ▸ mem_insert_self U D)
      have hmiss := disjoint_left.mp (h.feasible.disjoint (mem_filter.mp hu).1 hg hne) hw
      exact ⟨u,hu',disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hdis,
        disjoint_singleton_left.mpr (fun hm => hmiss (subset_support hu' hm))⟩⟩
    · rwa [show ({d,w} : Finset _) = {w,d} from pair_comm _ _]
  · rw [card_singleton]
    omega
  · rw [card_singleton]
    omega

end Tuza

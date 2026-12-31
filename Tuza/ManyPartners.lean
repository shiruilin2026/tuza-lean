import Tuza.OneBase

/-! # External witnesses and repeated partners (§5.1)

A set of requested edges is freed by keeping one avoiding page in each
affected book. No book base is created and the number of groups stays
fixed. A witness using one of these books now either has the retained
page as a single partner or is free. A free witness scores three instead
of one. This permits the comparison of group counts in every score tie.
-/

namespace Tuza
open Finset

variable {E : Type*} [DecidableEq E] {H P Q : Finset (Finset E)}
  {F D A : GroupFamily E} {t X : Finset E} {d : E}

/-- Keeping a page in every touched group costs at most one point per
occupied request and preserves the number of groups. -/
theorem IsFeasible.trim_avoiding (h : IsFeasible H F) (h3 : TripleSystem H)
    (hav : Avoidable F X) :
    ∃ A, IsFeasible H A ∧ occupied A ⊆ occupied F \ X ∧ bases A ⊆ bases F ∧
      score F ≤ score A + (X ∩ occupied F).card ∧ A.card = F.card := by
  let R := touched F X
  have hR : R ⊆ F := filter_subset _ _
  obtain ⟨P,hp,hc,hsel⟩ := (h.mono hR).select_pages h3 (Disjoint X)
    (fun g hg => hav g (hR hg))
  have hocc : occupied (allSingles P) ⊆ occupied R := by
    rw [occupied_allSingles]
    exact biUnion_subset.mpr fun u hu => (hsel _ hu).2
  have hd := (h.disjoint_parts hR).mono_left hocc
  have hd' := hp.feasible.disjoint_of_occupied h3 hd
  refine ⟨_,hp.feasible.union (h.mono sdiff_subset) hd,?_,?_,?_,?_⟩
  · rw [occupied_union]
    intro e he
    rcases mem_union.mp he with he|he
    · refine mem_sdiff.mpr ⟨occupied_mono hR (hocc he),?_⟩
      rw [occupied_allSingles] at he
      obtain ⟨u,hu,heu⟩ := mem_biUnion.mp he
      exact disjoint_right.mp (hsel _ hu).1 heu
    · exact mem_sdiff.mpr ⟨occupied_mono sdiff_subset he,disjoint_right.mp
        (disjoint_untouched F X) he⟩
  · intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hg
      simp at hgc
    · exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hg).1,hgc⟩,heg⟩
  · have ht : R.card ≤ (X ∩ occupied F).card := h.card_touched X
    have hb : (books R).card ≤ R.card := card_filter_le _ _
    have hf : score F = 3 * R.card + (books R).card + score (F \ R) := by
      change score F = score R + score (F \ R)
      rw [← score_union (show Disjoint R (F \ R) from disjoint_sdiff),union_sdiff_of_subset hR]
    rw [score_union hd',score_allSingles,hc]
    omega
  · rw [card_union_of_disjoint hd',allSingles,card_image_of_injective _ singleton_injective,hc,
      add_comm,card_sdiff_add_card_eq_card hR]

/-- Shrinking the occupied support without introducing any new base
preserves the partner condition unless the witness has become free. -/
theorem HasPartner.restrict_or_free (ht : HasPartner F t)
    (ha : IsFeasible H A) (ho : occupied A ⊆ occupied F) (hb : bases A ⊆ bases F) :
    Disjoint t (occupied A) ∨ HasPartner A t := by
  obtain ⟨g,hg,⟨hc,hmiss⟩,hother⟩ := ht
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have het : e ∈ t :=
    (mem_inter.mp (show e ∈ t ∩ support g by rw [he]; simp)).1
  refine ha.free_or_partner (f := e) ?_ ?_
  · intro a hat hao
    obtain ⟨j,hj,haj⟩ := mem_biUnion.mp (ho hao)
    have hje : j = g := by_contra fun hn => disjoint_left.mp (hother j hj hn) hat haj
    subst j
    exact mem_singleton.mp (he ▸ mem_inter.mpr ⟨hat,haj⟩)
  · intro hm
    obtain ⟨j,hj,hej⟩ := mem_biUnion.mp (hb hm)
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    have hje : j = g := by_contra fun hn =>
      disjoint_left.mp (hother j hj hn) het (fixed_subset j hej)
    subst j
    obtain ⟨u,hu,hd⟩ := hmiss hjc
    exact disjoint_left.mp hd het ((mem_fixed_iff.mp hej).2 _ hu)

/-- Freely insertable witnesses only strengthen the partner gain. In
a tie there could have been no free witness. -/
theorem partner_gain_or_free (h3 : TripleSystem H) (ha : IsFeasible H A)
    (hq : IsPacking H Q)
    (huse : ∀ t ∈ Q, Disjoint t (occupied A) ∨ HasPartner A t) :
    PartnerGain H A Q := by
  let B := Q.filter fun t => Disjoint t (occupied A)
  have hB : B ⊆ Q := filter_subset _ _
  have hrem (t) (ht : t ∈ Q \ B) : HasPartner A t := by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    exact (huse _ ht).resolve_left (fun hd => hn (mem_filter.mpr ⟨ht,hd⟩))
  obtain ⟨L,hL,hs,hgain,hsize⟩ :=
    partner_gain h3 ha (hq.restrictTo sdiff_subset) hrem
  have hb := (hq.restrictTo hB).feasible
  have hd : Disjoint (occupied (allSingles B)) (occupied L) := by
    rw [occupied_allSingles]
    refine (disjoint_biUnion_left _ _ _).mpr fun t ht => Disjoint.mono_right hs ?_
    refine disjoint_union_right.mpr ⟨(mem_filter.mp ht).2,?_⟩
    exact (disjoint_biUnion_right _ _ _).mpr fun u hu =>
      hq.2 (hB ht) (mem_sdiff.mp hu).1 (fun he => (mem_sdiff.mp hu).2 ((show t = u from he) ▸ ht))
  have hdis := hb.disjoint_of_occupied h3 hd
  have hc := card_sdiff_add_card_eq_card hB
  refine ⟨_,hb.union hL hd,?_,?_,?_⟩
  · rw [occupied_union,occupied_allSingles]
    refine union_subset ?_ (Subset.trans hs (union_subset_union (Subset.refl _) ?_))
    · exact Subset.trans (biUnion_subset_biUnion_of_subset_left id hB) subset_union_right
    · exact biUnion_subset_biUnion_of_subset_left id sdiff_subset
  · rw [score_union hdis,score_allSingles]
    omega
  · rw [score_union hdis,score_allSingles,card_union_of_disjoint hdis,
      allSingles,card_image_of_injective _ singleton_injective]
    omega

/-- Delete the groups in D, free the avoidable set X and add P and its
external witnesses Q. In a score tie it suffices to insert fewer new
singles than the number of groups removed. -/
theorem IsOptimal.many_avoidable (h : IsOptimal H F) (h3 : TripleSystem H)
    (hd : D ⊆ F) (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hav : Avoidable (F \ D) X)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ X)
    (hpartner : ∀ u ∈ Q, HasPartner (F \ D) u)
    (hpay : score D + (X ∩ occupied (F \ D)).card ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + (X ∩ occupied (F \ D)).card < 3 * P.card + Q.card) :
    False := by
  obtain ⟨A,ha,hos,hb,hcost,hcard⟩ := (h.feasible.mono (show F \ D ⊆ F from sdiff_subset)).trim_avoiding h3 hav
  obtain ⟨L,hL,hsub,hgain,hsize⟩ := partner_gain_or_free h3 ha hq fun t ht =>
    (hpartner _ ht).restrict_or_free ha (Subset.trans hos sdiff_subset) hb
  have hfree : Disjoint (P.biUnion id) (occupied A) := by
    refine disjoint_left.mpr fun e he hea => ?_
    obtain ⟨her,hen⟩ := mem_sdiff.mp (hos hea)
    exact (ho _ he (occupied_mono sdiff_subset her)).elim
      (fun hm => disjoint_left.mp (h.feasible.disjoint_parts hd) hm her) hen
  have hdis : Disjoint (occupied (allSingles P)) (occupied L) := by
    rw [occupied_allSingles]
    exact (disjoint_union_right.mpr ⟨hfree,hpq⟩).mono_right hsub
  have hnew := hp.feasible.union hL hdis
  have hsc := score_union (hp.feasible.disjoint_of_occupied h3 hdis)
  rw [score_allSingles] at hsc
  have hold := score_union (show Disjoint D (F \ D) from disjoint_sdiff)
  rw [union_sdiff_of_subset hd] at hold
  have hm := h.maximal hnew
  have hmin := h.fewest hnew (by omega)
  have hle := hsize (by omega)
  have hc := card_sdiff_add_card_eq_card hd
  rw [card_union_of_disjoint (hp.feasible.disjoint_of_occupied h3 hdis),allSingles,
      card_image_of_injective _ singleton_injective] at hmin
  omega

/-- External witnesses may share partners, even across several deleted
singles. No extra spoke is needed by the packing P. -/
theorem IsOptimal.many_partners (h : IsOptimal H F) (h3 : TripleSystem H)
    (hd : D ⊆ F) (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D)
    (hpartner : ∀ u ∈ Q, HasPartner (F \ D) u)
    (hpay : score D ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D < 3 * P.card + Q.card) : False := by
  refine h.many_avoidable h3 hd hp hq hpq (X := ∅) ?_
    (fun e he hm => .inl (ho _ he hm)) hpartner ?_ ?_
  · intro g hg
    obtain ⟨u,hu⟩ := (h.feasible.valid _ (mem_sdiff.mp hg).1).nonempty
    exact ⟨u,hu,by simp⟩
  · simpa using hpay
  · simpa using htie

/-- One extra spoke costs at most one point, even if its book is also
used by one or more witnesses. -/
theorem IsOptimal.many_partners_spoke (h : IsOptimal H F) (h3 : TripleSystem H)
    (hd : D ⊆ F) (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hdsp : d ∉ core (F \ D))
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e = d)
    (hpartner : ∀ u ∈ Q, HasPartner (F \ D) u)
    (hpay : score D + 1 ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + 1 < 3 * P.card + Q.card) : False := by
  have hle : ({d} ∩ occupied (F \ D)).card ≤ 1 :=
    (card_le_card inter_subset_left).trans (card_singleton _).le
  refine h.many_avoidable h3 hd hp hq hpq
    ((h.feasible.mono sdiff_subset).avoid_noncore hdsp) ?_ hpartner (by omega) (by omega)
  intro e he hm
  simpa using ho _ he hm

end Tuza

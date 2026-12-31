import Tuza.BaseBatch

/-! # One base witness and a spoke on the opposite page (§5.1)

A request on the page opposite the input may prevent us from trimming
the target to avoid both. Retain a page avoiding the input alone. The
triangle requiring the extra spoke can then be treated as a partner
witness, with the resulting saving of one group in a score tie.
-/
namespace Tuza
open Finset

section General

variable {E : Type*} [DecidableEq E] {H P Q : Finset (Finset E)}
  {F D A : GroupFamily E} {c : ℕ} {w : E}

/-- Compare an intermediate family A, obtained after dropping D and
spending at most c points, with the optimum after inserting P and Q. -/
theorem IsOptimal.batch_free (h : IsOptimal H F) (h3 : TripleSystem H)
    (hD : D ⊆ F) (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ha : IsFeasible H A) (hcost : score (F \ D) ≤ score A + c)
    (hcard : A.card ≤ (F \ D).card)
    (hfree : Disjoint (P.biUnion id) (occupied A))
    (hpartner : ∀ t ∈ Q, Disjoint t (occupied A) ∨ HasPartner A t)
    (hpay : score D + c ≤ 3 * P.card + Q.card)
    (htie : P.card < D.card ∨ score D + c < 3 * P.card + Q.card) : False := by
  obtain ⟨L,hL,hsub,hgain,hsize⟩ := partner_gain_or_free h3 ha hq hpartner
  have hdis : Disjoint (occupied (allSingles P)) (occupied L) := by
    rw [occupied_allSingles]
    exact (disjoint_union_right.mpr ⟨hfree,hpq⟩).mono_right hsub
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

/-- If one occupied edge remains, reclassify its unique user as a
partner witness. In a tie the comparison allows one extra member of P. -/
theorem IsOptimal.batch_one_edge (h : IsOptimal H F) (h3 : TripleSystem H)
    (hD : D ⊆ F) (hp : IsPacking H P) (hq : IsPacking H Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (ha : IsFeasible H A) (hcost : score (F \ D) ≤ score A + c)
    (hcard : A.card ≤ (F \ D).card)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied A → e = w)
    (hw : w ∉ bases A)
    (hpartner : ∀ t ∈ Q, Disjoint t (occupied A) ∨ HasPartner A t)
    (hpay : score D + c + 2 ≤ 3 * P.card + Q.card)
    (htie : P.card ≤ D.card ∨ score D + c + 2 < 3 * P.card + Q.card) : False := by
  by_cases hm : w ∈ P.biUnion id
  case neg =>
    refine h.batch_free h3 hD hp hq hpq ha hcost hcard ?_ hpartner (by omega) (by omega)
    exact disjoint_left.mpr fun e he hea => hm ((ho _ he hea) ▸ he)
  obtain ⟨t,ht,hwt⟩ := mem_biUnion.mp hm
  have htq := (disjoint_biUnion_left _ _ _).mp hpq t ht
  have htq' : t ∉ Q := fun he =>
    disjoint_left.mp htq hwt (mem_biUnion.mpr ⟨t,he,hwt⟩)
  have hp' := hp.restrictTo (show P.erase t ⊆ P from erase_subset _ _)
  have hq' := hq.insert (hp.1 ht) ((disjoint_biUnion_right _ _ _).mp htq)
  have hpt : Disjoint ((P.erase t).biUnion id) t := by
    refine (disjoint_biUnion_left _ _ _).mpr fun u hu => ?_
    exact hp.2 (mem_erase.mp hu).2 ht (mem_erase.mp hu).1
  have hps : (P.erase t).biUnion id ⊆ P.biUnion id :=
    biUnion_subset_biUnion_of_subset_left id (erase_subset _ _)
  have hpq' : Disjoint ((P.erase t).biUnion id) ((insert t Q).biUnion id) := by
    rw [biUnion_insert]
    exact disjoint_union_right.mpr ⟨hpt,hpq.mono_left hps⟩
  have hpos := card_pos.mpr (show P.Nonempty from ⟨_,ht⟩)
  refine h.batch_free h3 hD hp' hq' hpq' ha hcost hcard ?_ ?_ ?_ ?_
  · exact disjoint_left.mpr fun e he hea =>
      disjoint_left.mp hpt he (by rw [ho e (hps he) hea]; exact hwt)
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ha.free_or_partner (fun e he => ho _ (mem_biUnion.mpr ⟨u,ht,he⟩)) hw
    · exact hpartner _ hu
  · rw [card_erase_of_mem ht,card_insert_of_notMem htq']
    omega
  · rw [card_erase_of_mem ht,card_insert_of_notMem htq']
    omega

end General

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F D : GroupFamily (Sym2 V)} {P Q : Finset (Finset (Sym2 V))}
  {U : PageGroup (Sym2 V)} {d w : Sym2 V}

/-- A spare allowance at the spoke suffices even when the input and
the spoke are opposite in a common target. No joint avoidance is needed. -/
theorem IsOptimal.base_batch_noncore (h : IsOptimal (triangles G) F)
    (hD : D ⊆ F) (hu : U ∈ books F) (hun : U ∉ D)
    (hd : d ∈ closings G U) (hdc : d ∉ core F) (hwc : w ∉ core F)
    (hp : IsPacking (triangles G) P) (hq : IsPacking (triangles G) Q)
    (hpq : Disjoint (P.biUnion id) (Q.biUnion id))
    (hdp : d ∉ P.biUnion id) (hdq : d ∉ Q.biUnion id)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges U ∨ e = w)
    (hpartner : ∀ t ∈ Q, HasPartner (F \ D) t)
    (hpay : score D + 3 ≤ 3 * P.card + Q.card)
    (htie : P.card ≤ D.card ∨ score D + 3 < 3 * P.card + Q.card) : False := by
  by_cases heq : d = w
  · refine h.base_batch hD hu hun hd hdc hp hq hpq hdp hdq ?_ hpartner (by omega) (by omega)
    intro e he hm
    exact (ho e he hm).imp_right fun h => h.resolve_right fun hh => hdp ((hh.trans heq.symm) ▸ he)
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  have hu' : U ∈ books (F \ D) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hun⟩,hc⟩
  have hav : Avoidable ((F \ D) \ {U}) (insert d ∅) := fun g hg =>
    h.feasible.avoid_noncore hdc g (mem_sdiff.mp (mem_sdiff.mp hg).1).1
  obtain ⟨A,ha,hos,hfree,hb,hcost,hcard⟩ :=
    (h.feasible.mono sdiff_subset).turn_batch hu' hd (by simp) (by simp) hav
  rw [card_empty,Nat.add_zero] at hcost
  refine h.batch_one_edge (w := w) (triangles_triple G) hD hp hq hpq ha hcost
    hcard.le ?_ ?_ ?_ (by omega) (by omega)
  · intro e he hea
    have her := (mem_insert.mp (hos hea)).resolve_left (fun heq => hdp (heq ▸ he))
    exact ((ho _ he (occupied_mono sdiff_subset her)).resolve_left
      (fun hm => disjoint_left.mp (h.feasible.disjoint_parts hD) hm her)).resolve_left
      (fun hm => disjoint_left.mp hfree hea (mem_union_left _ hm))
  · intro hw
    obtain ⟨g,hg,hgw⟩ := mem_biUnion.mp ((mem_insert.mp (hb hw)).resolve_left (Ne.symm heq))
    exact hwc (mem_biUnion.mpr ⟨g,(mem_sdiff.mp (mem_filter.mp hg).1).1,hgw⟩)
  · exact fun t ht => (hpartner _ ht).restrict_away
      (fun hm => hdq (mem_biUnion.mpr ⟨t,ht,hm⟩)) ha hos hb

end Tuza

import Tuza.TwoRequests

/-!
# The exceptional exchange on a common target (§3.2)

The two closing requests are on the same page of an ordinary target.
Retaining the other page costs only one point. A further noncore edge
outside the target can therefore be freed in the same exchange.
-/

namespace Tuza
open Finset Sym2

section Exchanges

variable {E : Type*} [DecidableEq E] {M : Finset (Finset E)}
  {H R L : GroupFamily E} {X : Finset E}

/-- Bound the external loss by the number of groups that must avoid
the extra edges. Several requests hitting the same book cost one point
in total whenever the book has a page avoiding them all. -/
theorem IsOptimal.exchange_touched (h : IsOptimal M H) (h3 : TripleSystem M)
    (hR : R ⊆ H) (hL : IsFeasible M L) (ha : Avoidable (H \ R) X)
    (he : ∀ e ∈ occupied L, e ∈ occupied (H \ R) → e ∈ X) :
    score L ≤ score R + (touched (H \ R) X).card := by
  let A := touched (H \ R) X
  have has : A ⊆ H \ R := filter_subset _ _
  have har : A ⊆ H := Subset.trans has sdiff_subset
  have ha' : Avoidable A X := fun g hg => ha g (has hg)
  obtain ⟨Q,hQ,hc,hsel⟩ := (h.feasible.mono har).select_pages h3 (Disjoint X) ha'
  have hsat : Disjoint (occupied L) (occupied (allSingles Q)) := by
    rw [occupied_allSingles]
    refine (disjoint_biUnion_right _ _ _).mpr fun t ht => disjoint_left.mpr ?_
    intro e heL het
    exact disjoint_left.mp (hsel _ ht).1 (he _ heL (occupied_mono has ((hsel _ ht).2 het))) het
  have hsub := union_subset hR har
  have hrest : Disjoint (occupied L) (occupied (H \ (R ∪ A))) := by
    have eq : H \ (R ∪ A) = (H \ R) \ A := by
      ext i
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq]
    refine disjoint_left.mpr fun e heL her => ?_
    exact disjoint_left.mp (disjoint_untouched (H \ R) X)
      (he _ heL (occupied_mono sdiff_subset her)) her
  have hsQ : occupied (allSingles Q) ⊆ occupied (R ∪ A) := by
    rw [occupied_allSingles]
    exact biUnion_subset.mpr fun t ht =>
      Subset.trans (hsel t ht).2 (occupied_mono subset_union_right)
  have hd : Disjoint (occupied (L ∪ allSingles Q)) (occupied (H \ (R ∪ A))) := by
    rw [occupied_union]
    exact disjoint_union_left.mpr ⟨hrest,(h.feasible.disjoint_parts hsub).mono_left hsQ⟩
  have hm := (h.exchange h3 hsub (hL.union hQ.feasible hsat) hd).1
  have hdis : Disjoint R A := disjoint_sdiff_self_right.mono_right has
  rw [score_union (hL.disjoint_of_occupied h3 hsat),score_allSingles,hc,score_union hdis] at hm
  have hbooks : (books A).card ≤ A.card := card_filter_le _ _
  have hs : score A ≤ 3 * A.card + A.card := by unfold score; omega
  change score L ≤ score R + A.card
  omega

/-- A common page avoiding the two inputs and an independent noncore edge
require at most two changes, even if the latter edge is unoccupied. -/
theorem IsFeasible.shared_requests (h : IsFeasible M H) {k : PageGroup E} {d e w : E}
    (hk : k ∈ H) (hd : d ∈ support k) (he : e ∈ support k)
    (hkeep : ∃ t ∈ k, d ∉ t ∧ e ∉ t) (hw : w ∉ core H) (hwk : w ∉ support k) :
    Avoidable H {d,e,w} ∧ (touched H {d,e,w}).card ≤ 2 := by
  have other {g} (hg : g ∈ H) (hne : g ≠ k) : d ∉ support g ∧ e ∉ support g :=
    ⟨disjoint_right.mp (h.disjoint hg hk hne) hd,disjoint_right.mp (h.disjoint hg hk hne) he⟩
  constructor
  · intro g hg
    by_cases hne : g = k
    · subst g
      obtain ⟨t,ht,hdt,het⟩ := hkeep
      exact ⟨t,ht,disjoint_insert_left.mpr ⟨hdt,disjoint_insert_left.mpr ⟨het,
        disjoint_singleton_left.mpr (fun hwt => hwk (subset_support ht hwt))⟩⟩⟩
    obtain ⟨t,ht,hwt⟩ := h.avoid_noncore hw g hg
    obtain ⟨hdg,heg⟩ := other hg hne
    exact ⟨t,ht,disjoint_insert_left.mpr ⟨fun hdt => hdg (subset_support ht hdt),
      disjoint_insert_left.mpr ⟨fun het => heg (subset_support ht het),hwt⟩⟩⟩
  · have hs : touched H {d,e,w} ⊆ insert k (touched H {w}) := by
      intro g hg
      obtain ⟨hg,hmeet⟩ := mem_filter.mp hg
      by_cases hne : g = k
      · exact mem_insert.mpr (.inl hne)
      obtain ⟨hdg,heg⟩ := other hg hne
      exact mem_insert_of_mem (mem_filter.mpr ⟨hg,fun hwg =>
        hmeet (disjoint_insert_left.mpr ⟨hdg,disjoint_insert_left.mpr ⟨heg,hwg⟩⟩)⟩)
    have hc : (touched H {w}).card ≤ 1 := (h.card_touched {w}).trans
      ((card_le_card inter_subset_left).trans (card_singleton _).le)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hc))

end Exchanges

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H D : GroupFamily (Sym2 V)} {P : Finset (Finset (Sym2 V))}
    {a b k : PageGroup (Sym2 V)} {d e w : Sym2 V}

/-- The exceptional case of the two-source trade. The inserted packing
may use an extra red edge w. The two inputs on k together cost one
point, leaving one more available for w. -/
theorem IsOptimal.shared_trade (h : IsOptimal (triangles G) H)
    (ha : a ∈ books H) (hb : b ∈ books H) (hab : a ≠ b)
    (hd : d ∈ closings G a) (he : e ∈ closings G b) (hne : d ≠ e)
    (hs : D ⊆ H) (had : a ∉ D) (hbd : b ∉ D)
    (hp : IsPacking (triangles G) P) (hc : score D + 3 ≤ 3 * P.card)
    (hdp : d ∉ P.biUnion id) (hep : e ∉ P.biUnion id)
    (hin : ∀ x ∈ P.biUnion id, x ∈ occupied H →
      x ∈ occupied D ∨ x ∈ fixedEdges a ∨ x ∈ fixedEdges b ∨ x = w)
    (hk : k ∈ H) (hdk : d ∈ support k) (hek : e ∈ support k)
    (hkeep : ∃ t ∈ k, d ∉ t ∧ e ∉ t)
    (hw : w ∉ core H) (hwk : w ∉ support k) (hwa : w ∉ support a) (hwb : w ∉ support b) :
    False := by
  have h3 := triangles_triple G
  obtain ⟨ha,hac⟩ := mem_filter.mp ha
  obtain ⟨hb,hbc⟩ := mem_filter.mp hb
  have hak : a ≠ k := fun hh => (mem_closings.mp hd).2.1 (hh.symm ▸ hdk)
  have hbk : b ≠ k := fun hh => (mem_closings.mp he).2.1 (hh.symm ▸ hek)
  have hdb := disjoint_right.mp (h.feasible.disjoint hb hk hbk) hdk
  have hea := disjoint_right.mp (h.feasible.disjoint ha hk hak) hek
  have hdis := h.feasible.disjoint ha hb hab
  obtain ⟨u,hu,hcu,_,hsu,hfu⟩ := (h.feasible.valid _ ha).turn hac hd
  obtain ⟨v,hv,hcv,_,hsv,hfv⟩ := (h.feasible.valid _ hb).turn hbc he
  have huv : Disjoint (support u) (support v) := by
    apply Disjoint.mono hsu hsv
    exact disjoint_insert_left.mpr ⟨fun hm => (mem_insert.mp hm).elim hne hdb,
      disjoint_insert_right.mpr ⟨hea,hdis⟩⟩
  have haD : Disjoint (support a) (occupied D) :=
    (disjoint_biUnion_right _ _ _).mpr fun i hi =>
      h.feasible.disjoint ha (hs hi) (fun hh => had (hh.symm ▸ hi))
  have hbD : Disjoint (support b) (occupied D) :=
    (disjoint_biUnion_right _ _ _).mpr fun i hi =>
      h.feasible.disjoint hb (hs hi) (fun hh => hbd (hh.symm ▸ hi))
  have hpu : Disjoint (P.biUnion id) (support u) := by
    refine disjoint_left.mpr fun x hxp hxu => ?_
    have hxa := (mem_insert.mp (hsu hxu)).resolve_left (fun hh => hdp (hh ▸ hxp))
    rcases hin x hxp (support_subset_occupied ha hxa) with hh|hh|hh|hh
    · exact disjoint_left.mp haD hxa hh
    · exact disjoint_left.mp hfu hxu hh
    · exact disjoint_left.mp hdis hxa (fixed_subset _ hh)
    · exact hwa (hh ▸ hxa)
  have hpv : Disjoint (P.biUnion id) (support v) := by
    refine disjoint_left.mpr fun x hxp hxv => ?_
    have hxb := (mem_insert.mp (hsv hxv)).resolve_left (fun hh => hep (hh ▸ hxp))
    rcases hin x hxp (support_subset_occupied hb hxb) with hh|hh|hh|hh
    · exact disjoint_left.mp hbD hxb hh
    · exact disjoint_left.mp hdis (fixed_subset _ hh) hxb
    · exact disjoint_left.mp hfv hxv hh
    · exact hwb (hh ▸ hxb)
  obtain ⟨h₁,hs₁⟩ := hu.feasible.paste_score h3 hv.feasible (by simpa using huv)
  obtain ⟨h₂,hs₂⟩ := hp.feasible.paste_score h3 h₁ (by
    rw [occupied_allSingles,occupied_union,occupied_singleton,occupied_singleton]
    exact disjoint_union_right.mpr ⟨hpu,hpv⟩)
  let R : GroupFamily (Sym2 V) := {a} ∪ ({b} ∪ D)
  have hR : R ⊆ H := union_subset (singleton_subset_iff.mpr ha)
    (union_subset (singleton_subset_iff.mpr hb) hs)
  have hcost : score R = score {a} + (score {b} + score D) := by
    unfold R
    rw [score_union (disjoint_singleton_left.mpr (by simp [hab,had])),
      score_union (disjoint_singleton_left.mpr hbd)]
  have hrest := h.feasible.disjoint_parts hR
  have haR : a ∈ R := by simp [R]
  have hbR : b ∈ R := by simp [R]
  have hDR : D ⊆ R := Subset.trans subset_union_right subset_union_right
  obtain ⟨hav,hcount⟩ := h.feasible.shared_requests hk hdk hek hkeep hw hwk
  have hav' : Avoidable (H \ R) {d,e,w} := fun j hj => hav _ (mem_sdiff.mp hj).1
  have hh := h.exchange_touched h3 hR h₂ hav' (by
    intro x hx ho
    rw [occupied_union,occupied_allSingles,occupied_union,occupied_singleton,
      occupied_singleton,mem_union,mem_union] at hx
    have hn : x ∉ occupied R := fun hm => disjoint_left.mp hrest hm ho
    rcases hx with hx|hx|hx
    · rcases hin _ hx (occupied_mono sdiff_subset ho) with hm|hm|hm|hm
      · exact False.elim (hn (occupied_mono hDR hm))
      · exact False.elim (hn (support_subset_occupied haR (fixed_subset _ hm)))
      · exact False.elim (hn (support_subset_occupied hbR (fixed_subset _ hm)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr hm))
    · exact mem_insert.mpr (.inl ((mem_insert.mp (hsu hx)).resolve_right
        fun hm => hn (support_subset_occupied haR hm)))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl ((mem_insert.mp (hsv hx)).resolve_right
        fun hm => hn (support_subset_occupied hbR hm)))))
  have hle : (touched (H \ R) {d,e,w}).card ≤ 2 :=
    (card_le_card (touched_mono sdiff_subset _)).trans hcount
  rw [hs₂,hs₁,score_allSingles,hcost,hcu,hcv] at hh
  omega

end Tuza

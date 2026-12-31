import Tuza.AnchorPrices
import Tuza.AnchorResults

/-! # Lemma 23.1 with an excess supported on the anchor region -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]

theorem localized_bills :
    PaperBills G (B ∪ O) (X.localExcess - 10 * X.pagePending.card - (X.sites.card : ℝ)/4 -
      6 * X.moveSites.card - 3/2 * X.fanMembers.card) := by
  refine (N.page_bills hb hm X hi hr X.localizedPrice
    (fun P L _ hu => X.localized_prices N.optimal hi P L hu)).mono ?_
  linarith only [X.local_shortfall N.optimal hi]

/-- The full analytic hypotheses hold as soon as one pending page in
four or fewer requires more than 76 units. Other credits can also pay. -/
theorem localized_bills_zero (ha : 160 * X.costlyPages.card ≤
    40 * X.pagePending.card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card) :
    PaperBills G (B ∪ O) 0 := by
  have hc := (Nat.cast_le (α := ℝ)).mpr ha
  push_cast at hc
  exact (N.localized_bills hb hm X hi hr).mono (by linarith only [hc,X.local_excess_bound])

include X in
theorem localized_region_bills :
    PaperBills G (B ∪ O) (30 * (nu (anchorRegion G) : ℝ)) := by
  have ht := (Nat.cast_le (α := ℝ)).mpr (card_le_card X.costly_pages_sub)
  have hs := (Nat.cast_le (α := ℝ)).mpr (X.costly_count N.optimal hi)
  exact (N.localized_bills hb hm X hi hr).mono (by
    linarith only [ht,hs,X.local_excess_bound,Nat.cast_nonneg (α := ℝ) X.sites.card,
      Nat.cast_nonneg (α := ℝ) X.moveSites.card,Nat.cast_nonneg (α := ℝ) X.fanMembers.card])

omit hb hm hi hr in
theorem region_bills : PaperBills G (B ∪ O) (30 * (nu (anchorRegion G) : ℝ)) := by
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y inferInstance
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  exact N.localized_region_bills hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
    ((congrArg card hr).trans (card_image_of_injOn Y.inj))

end NormalBlocks

theorem bound_anchor_region (G : SimpleGraph V) :
    80 * coveringNumber G + 64 * deficit (triangles G) ≤
      196 * packingNumber G + 15 * nu (anchorRegion G) := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨T,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized inferInstance
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [N.region_bills.estimate]
  have h0 : IsCover (triangles G) ∅ := fun T h => False.elim (hn ⟨T,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have := thirteen_fifths_deficit G
  omega

theorem small_anchor_region (ha : 15 * nu (anchorRegion G) ≤ 64 * deficit (triangles G)) :
    Bound49 G := by
  have := bound_anchor_region G
  unfold Bound49
  omega

end
end Tuza

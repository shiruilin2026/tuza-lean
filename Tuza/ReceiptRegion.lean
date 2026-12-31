import Tuza.ReceiptFinalBills
import Tuza.AnchorSum

/-! # A graph-only price bound using heavy neighborhoods at anchored books -/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Edges V}

/-- Anchored region restricted to triangles whose edge neighborhoods
jointly require more than the 21 bits allowed in the local bill. -/
def wideRegion (G : SimpleGraph V) := (anchorRegion G).filter fun S =>
  21 < (ColorPlan.contactVertices G S).card

theorem wide_has_eight (h : S ∈ wideRegion G) :
    ∃ e ∈ S, 8 ≤ ((triangles G).filter (e ∈ ·)).card := by
  obtain ⟨hs,hl⟩ := mem_filter.mp h
  by_contra hn
  push Not at hn
  exact hl.not_ge (ColorPlan.contact_vertices_seven (mem_filter.mp hs).1
    fun e he => Nat.le_of_lt_succ (hn e he))

namespace ColorPlan.RegularIndex
variable [Nonempty V] (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def wideUnpaid := X.outstanding.filter fun i => 21 < (contactVertices G (X.entry i)).card

theorem residual_count :
    X.residualUnits ≤ 62 * X.outstanding.card + 58 * X.wideUnpaid.card := by
  have hsum : ∑ i ∈ X.outstanding,
      (62 + if 21 < (contactVertices G (X.entry i)).card then 58 else 0) =
      62 * X.outstanding.card + 58 * X.wideUnpaid.card := by
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
    simp [wideUnpaid,mul_comm]
  rw [← hsum]
  refine sum_le_sum fun i _ => ?_
  split
  · exact X.fallback_cap i
  simpa using X.fallback_small (i := i) (le_of_not_gt (by assumption))

include h hi in
theorem regional_counts :
    X.outstanding.card ≤ nu (anchorRegion G) ∧ X.wideUnpaid.card ≤ nu (wideRegion G) := by
  refine ⟨(card_le_card (X.outstanding_local.trans X.claim_costly_sub)).trans
    (X.costly_count h hi),?_⟩
  have hp : IsPacking (wideRegion G) (X.wideUnpaid.image X.entry) := by
    constructor
    · intro S hs
      obtain ⟨i,hu,rfl⟩ := mem_image.mp hs
      obtain ⟨hm,hd⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(h.feasible.valid _ (X.entry_single i)).subset
        (mem_singleton_self _),X.costly_near h hi (X.claim_costly_sub (X.outstanding_local hm))⟩,hd⟩
    intro S hs T ht hne
    obtain ⟨i,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hv,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mpr fun _ he he' => hne (congrArg _ (X.away h he he'))
  simpa only [card_image_of_injective _ X.entry.injective] using hp.card_le

end ColorPlan.RegularIndex

namespace NormalBlocks
variable [Nonempty V] (N : NormalBlocks G O B)
include N

theorem wide_bills :
    PaperBills G (B ∪ O) (31/2 * (nu (anchorRegion G) : ℝ) + 29/2 * nu (wideRegion G)) := by
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y inferInstance
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  have hi := C.distinct_of_sources N.optimal.feasible Y hr
  have ht := N.repriced_bills hb hm X hi
  have hs := N.supplement_bound
  rw [← (congrArg card hr).trans (card_image_of_injOn Y.inj)] at hs
  obtain ⟨ha,hw⟩ := X.regional_counts N.optimal hi
  have hd := X.residual_count.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hw))
  have hc := (Nat.cast_le (α := ℝ)).mpr hd
  have hn := (Nat.cast_le (α := ℝ)).mpr hs
  push_cast at hc hn
  refine ht.mono ?_
  linarith only [hc,hn,X.reduced_caps.2.2.1,Nat.cast_nonneg (α := ℝ) X.retainedSavings.card,
    Nat.cast_nonneg (α := ℝ) X.sites.card,Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card,Nat.cast_nonneg (α := ℝ) X.gSites21.card,
    Nat.cast_nonneg (α := ℝ) X.zSites19.card,Nat.cast_nonneg (α := ℝ) X.dSites19.card]

end NormalBlocks

theorem bound_wide_region (G : SimpleGraph V) :
    320 * coveringNumber G + 256 * deficit (triangles G) ≤
      784 * packingNumber G + 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨T,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized inferInstance
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [N.wide_bills.estimate]
  have h0 : IsCover (triangles G) ∅ := fun T h => False.elim (hn ⟨T,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have := thirteen_fifths_deficit G
  omega

end
end Tuza


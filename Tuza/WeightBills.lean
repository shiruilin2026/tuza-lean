import Tuza.AnchorWeight

/-! # From the open claims to a weighted packing, without a budget hypothesis -/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Edges V}

namespace ColorPlan.RegularIndex
variable [Nonempty V] (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

omit [Nonempty V] in
theorem edge_price (i) : X.edgeUnits i ≤ 2 * anchorCost G (X.entry i) := by
  unfold anchorCost
  split
  · exact (X.edge_le i).trans (X.fallback_cap i)
  rename_i hn
  unfold edgeUnits
  split
  · rename_i ha
    exact X.fallback_small (le_of_not_gt (fun h => hn ⟨ha,h⟩))
  exact min_le_left _ _

include h hi in
theorem packing_debit : X.edgeTotal X.paidGZD19 ≤ 2 * packingWeight G := by
  let D := X.openClaims X.paidGZD19
  have hp : IsPacking (linkedRegion G) (D.image X.entry) := by
    constructor
    · intro S hs
      obtain ⟨i,hu,rfl⟩ := mem_image.mp hs
      have hh := X.claim_costly_sub (X.outstanding_local (X.after_outstanding21 X.all_prior21 hu))
      refine mem_filter.mpr ⟨(h.feasible.valid _ (X.entry_single i)).subset
        (mem_singleton_self _),or_iff_not_imp_left.mpr fun hn => ?_⟩
      exact X.detached_neighbor h hi hn hh
    intro S hs T ht hne
    obtain ⟨i,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hv,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mpr fun _ he he' => hne (congrArg _ (X.away h he he'))
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (weight_le hp))
  rw [anchorWeight,sum_image X.entry.injective.injOn,mul_sum]
  exact sum_le_sum (fun i _ => X.edge_price i)

end ColorPlan.RegularIndex

theorem NormalBlocks.packing_bills [Nonempty V] (N : NormalBlocks G O B) :
    PaperBills G (B ∪ O) ((packingWeight G : ℝ)/2) := by
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y inferInstance
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  have hi := C.distinct_of_sources N.optimal.feasible Y hr
  have hh := (congrArg card hr).trans (card_image_of_injOn Y.inj)
  apply (N.detached_excess hb hm hi X hh).mono
  have h := (Nat.cast_le (α := ℝ)).mpr (X.packing_debit N.optimal hi)
  push_cast at h
  linarith only [h,Nat.cast_nonneg (α := ℝ) X.jointBonus,
    Nat.cast_nonneg (α := ℝ) (NormalBlocks.jointCreditGZD19 O B X)]

end
end Tuza


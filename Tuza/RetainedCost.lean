import Tuza.DispTotal

/-! # The two complementary estimates cost at most 589/50 per pair or reserve site. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


def residualSites : SiteSet F := X.retainedSites \ X.openPairs

def outsideDebit (q : Fin (singleCount F) → ℝ) (i : Fin (singleCount F)) : ℝ :=
  if i ∈ X.retainedSites then q i else 13/2

include h hi

theorem retained_count :
    X.residualSites.card + (X.openPairs.card + X.reserveSites.card) = singleCount F := by
  have h₁ := card_le_card (X.open_hard.trans (X.hard_retained h hi))
  have h₂ := card_le_univ X.retainedSites
  rw [residualSites,card_sdiff_of_subset (X.open_hard.trans (X.hard_retained h hi)),
    reserveSites,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [Fintype.card_fin] at h₂
  omega

omit h hi in
theorem outside_debit (q : Fin (singleCount F) → ℝ) :
    (∑ i ∈ X.claimPending \ X.openPairs, X.outsideDebit q i) +
        min ((31:ℝ)/2 * X.openPairs.card) ((22:ℝ) * X.reserveSites.card) ≤
      (∑ i ∈ X.residualSites, q i) + 589/50 * ((X.openPairs.card : ℝ) + X.reserveSites.card) := by
  have hs : X.residualSites ⊆ X.claimPending \ X.openPairs :=
    sdiff_subset_sdiff X.retained_sub (Subset.refl _)
  have he : (X.claimPending \ X.openPairs) \ X.residualSites ⊆ X.reserveSites := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun ha => hn (mem_sdiff.mpr ⟨ha,(mem_sdiff.mp hi).2⟩)⟩
  have hv : ∀ i ∈ (X.claimPending \ X.openPairs) \ X.residualSites, X.outsideDebit q i = 13/2 :=
    fun i hi => ite_eq_right (mem_sdiff.mp (he hi)).2
  have hw : ∀ i ∈ X.residualSites, X.outsideDebit q i = q i :=
    fun i hi => ite_eq_left (mem_sdiff.mp hi).1
  rw [← sum_sdiff hs,sum_congr rfl hv,sum_congr rfl hw,sum_const,nsmul_eq_mul]
  have hx := (Nat.cast_le (α := ℝ)).mpr (card_le_card he)
  have h₁ := min_le_left ((31:ℝ)/2 * X.openPairs.card) ((22:ℝ) * X.reserveSites.card)
  have h₂ := min_le_right ((31:ℝ)/2 * X.openPairs.card) ((22:ℝ) * X.reserveSites.card)
  linarith only [hx,h₁,h₂]

end
end Tuza.ColorPlan.RegularIndex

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

theorem retained_cost (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.residualSites,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.residualSites, q i) +
        589/50 * ((X.openPairs.card : ℝ) + X.reserveSites.card) := by
  have hp := N.disp_estimate hb hm X hi hr (X.outsideDebit q) (by
    intro K P Z i hu
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    rw [ColorPlan.RegularIndex.outsideDebit]
    split
    · rename_i hh
      exact H K P Z i (mem_sdiff.mpr ⟨hh,hn⟩)
    rename_i hh
    rw [show (86:ℝ) + 13/2 = 185/2 by norm_num]
    exact X.reserve_price N.optimal hi K P _ _ hu hh)
  linarith only [hp,X.outside_debit q]

end NormalBlocks
end
end Tuza

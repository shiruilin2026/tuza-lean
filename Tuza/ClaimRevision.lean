import Tuza.ClaimObstruction

/-! # Accounting for the excess of each unresolved local purchase -/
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


variable (q : Fin (singleCount F) → ℝ)

def revisedPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else X.claimPrice i

theorem revision_gap :
    X.balanceGap X.paidSitesAll (X.revisedPrice q) + X.claimGap =
      X.balanceGap X.paidSitesAll X.claimPrice + ∑ i ∈ X.claimPending, q i := by
  have hs := X.claim_pending_sub.trans (X.page_pending_sub.trans X.pending_smaller)
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.revisedPrice q i - 86) hs,
    ← sum_sdiff (f := fun i => X.claimPrice i - 86) hs]
  have h₁ : ∀ i ∈ X.outsiders X.paidSitesAll \ X.claimPending,
      X.revisedPrice q i - 86 = X.claimPrice i - 86 := by
    intro i hi
    simp [revisedPrice,(mem_sdiff.mp hi).2]
  have h₂ : ∀ i ∈ X.claimPending,
      X.revisedPrice q i - 86 = q i := fun i hi => by simp [revisedPrice,hi]
  have h₃ : ∀ i ∈ X.claimPending, X.claimPrice i - 86 = X.poolPrice X.paidSitesAll i - 86 := by
    intro i hi
    obtain ⟨hu,hn⟩ := mem_filter.mp hi
    simp [claimPrice,hn,pagePrice,(mem_filter.mp hu).2]
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃,claimGap]
  ring

include h hi

theorem revision_cost :
    X.balanceGap X.paidSitesAll (X.revisedPrice q) ≤ X.extraCredit + ∑ i ∈ X.claimPending, q i := by
  linarith only [X.claim_shortfall h hi,X.revision_gap q]

theorem revision_prices (L : C.KLabels X.shortMembers)
    (H : ∀ i ∈ X.claimPending, X.ClaimObstruction i →
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i))
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (X.revisedPrice q i) := by
  unfold revisedPrice
  split
  · rename_i hc
    exact H i hc (X.claim_obstruction h hi hc)
  exact X.claim_prices h hi P K L hu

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

theorem revision_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending, X.ClaimObstruction i →
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + ∑ i ∈ X.claimPending, q i := by
  have hp := N.marked_total hb hm X hi hr (X.revisedPrice q)
    (fun K P L _ => X.revision_prices N.optimal hi K P q L (H K P L))
  linarith only [hp,X.revision_cost N.optimal hi q]

end NormalBlocks
end
end Tuza


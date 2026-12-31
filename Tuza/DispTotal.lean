import Tuza.DispFund

/-! # Two simultaneous global estimates for the open pairs -/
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


def dispDebit (j : Fin (singleCount F)) (q : Fin (singleCount F) → ℝ) (i : Fin (singleCount F)) :=
  if i ∈ X.openPairs then X.dispCharge j i else q i

def pairFallback (q : Fin (singleCount F) → ℝ) (i : Fin (singleCount F)) :=
  if i ∈ X.openPairs then (31:ℝ)/2 else q i

theorem open_sub : X.openPairs ⊆ X.claimPending := X.open_hard.trans X.hard_sub

variable (q' : Fin (singleCount F) → ℝ)
theorem disp_sum (ha : j ∈ X.openPairs) :
    (∑ i ∈ X.claimPending, X.dispDebit j q' i) =
      (∑ i ∈ X.claimPending \ X.openPairs, q' i) + 22 * X.reserveSites.card := by
  rw [← sum_sdiff X.open_sub]
  congr 1
  · exact sum_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [sum_congr rfl (show ∀ i ∈ X.openPairs, X.dispDebit j q' i = X.dispCharge j i from
      fun i hi => ite_eq_left hi)]
  rw [sum_eq_single_of_mem j ha]
  · exact ite_eq_left rfl
  intro i _ hn
  exact ite_eq_right hn

theorem fallback_sum :
    (∑ i ∈ X.claimPending, X.pairFallback q' i) =
      (∑ i ∈ X.claimPending \ X.openPairs, q' i) + 31/2 * X.openPairs.card := by
  rw [← sum_sdiff X.open_sub]
  congr 1
  · exact sum_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [sum_congr rfl (show ∀ i ∈ X.openPairs, X.pairFallback q' i = 31/2 from
      fun i hi => ite_eq_left hi),sum_const,nsmul_eq_mul,mul_comm]

include h hi
theorem disp_prices (ha : j ∈ X.openPairs) (Z : C.KLabels X.shortMembers)
    (hp : ∀ i ∈ X.claimPending \ X.openPairs,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q' i)) :
    X.NetJoint P K X.paidSitesAll (X.selectedRule Z)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (X.dispDebit j q') i) := by
  apply X.contracts_net_joint P K _ _ (X.dispContract j) (X.revisedPrice (X.dispDebit j q'))
  intro i hu
  by_cases hh : i ∈ X.openPairs
  · rw [revisedPrice,ite_eq_left (X.open_sub hh),dispDebit,ite_eq_left hh]
    exact X.contract_net K P _ _ _ (X.disp_pair h hi K P _ _ (X.hard_out (X.open_hard ha)) hh)
  refine X.direct_net K P _ _ _ ?_ (fun _ _ _ _ _ hm => hh (hm.1.symm ▸ ha))
  rw [revisedPrice]
  split
  · rename_i hi
    rw [dispDebit,ite_eq_right hh]
    exact hp i (mem_sdiff.mpr ⟨hi,hh⟩)
  exact X.claim_prices h hi P K Z hu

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

theorem disp_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.openPairs,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending \ X.openPairs, q i) +
        min ((31:ℝ)/2 * X.openPairs.card) ((22:ℝ) * X.reserveSites.card) := by
  have hp := N.revision_estimate hb hm X hi hr (X.pairFallback q) (by
    intro K P Z i hu _
    rw [ColorPlan.RegularIndex.pairFallback]
    split
    · rw [show (86:ℝ) + 31/2 = 203/2 by norm_num]
      exact X.selected_fallback N.optimal hi K P Z hu
    rename_i hn
    exact H K P Z i (mem_sdiff.mpr ⟨hu,hn⟩))
  rw [X.fallback_sum q,← add_assoc] at hp
  rw [add_min]
  refine le_min hp ?_
  by_cases ha : X.openPairs.Nonempty
  · obtain ⟨j,hj⟩ := ha
    have hs := N.net_total hb hm X hi hr (X.revisedPrice (X.dispDebit j q))
      (fun K P Z => X.disp_prices N.optimal hi K P q hj Z (H K P Z))
    have ht := X.revision_cost N.optimal hi (X.dispDebit j q)
    rw [X.disp_sum q hj] at ht
    linarith only [hs,ht]
  rw [show X.openPairs.card = 0 from card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ha),Nat.cast_zero,mul_zero,add_zero] at hp
  exact hp.trans (le_add_of_nonneg_right (by positivity))

end NormalBlocks
end
end Tuza

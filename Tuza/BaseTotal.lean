import Tuza.ReleaseRequests

/-! # One charge per distinct shared edge, independently of the number of users -/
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


variable (q' : Fin (singleCount F) → ℝ) {E : Edges V}

theorem shared_total (hj : j ∈ X.claimPending) (E : Edges V) :
    (∑ i ∈ X.claimPending, (q' i + sharedCost E j i)) =
      (∑ i ∈ X.claimPending, q' i) + 58 * E.card := by
  rw [sum_add_distrib]
  simp [sharedCost,hj]

include h hi

theorem shared_revision (Z : C.KLabels X.shortMembers) (hj : j ∈ X.claimPending)
    (he : E ⊆ C.blue)
    (H : ∀ i ∈ X.claimPending, X.SharedClaim K P X.paidSitesAll (X.selectedRule Z) E i (86 + q' i)) :
    X.NetJoint P K X.paidSitesAll (X.selectedRule Z)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (fun i => q' i + sharedCost E j i) i) := by
  apply X.contracts_net_joint P K _ _ (sharedSponsor E j)
    (X.revisedPrice (fun i => q' i + sharedCost E j i))
  intro i hut
  rw [revisedPrice]
  split
  · rename_i hi'
    rw [← add_assoc]
    exact X.collect_shared h K P _ _ he
      (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hj))) (H i hi')
  rename_i hn
  exact X.direct_net K P _ _ _ (X.claim_prices h hi P K Z hut)
    (fun _ _ _ _ _ hm => hn (hm.1.symm ▸ hj))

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
open ColorPlan.RegularIndex

theorem collective_estimate {E : Edges V} (he : E ⊆ C.blue)
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending,
      X.SharedClaim K P X.paidSitesAll (X.selectedRule L) E i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 58 * E.card := by
  by_cases hh : X.claimPending.Nonempty
  case neg =>
    exact (N.revision_estimate hb hm X hi hr q
      (fun _ _ _ i hu => False.elim (hh ⟨i,hu⟩))).trans
        (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj⟩ := hh
  have hp := N.net_total hb hm X hi hr (X.revisedPrice (fun i => q i + sharedCost E j i))
    (fun K P L => X.shared_revision N.optimal hi K P q L hj he (H K P L))
  have hc := X.revision_cost N.optimal hi (fun i => q i + sharedCost E j i)
  rw [X.shared_total q hj E] at hc
  linarith only [hp,hc]

theorem release_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.openPairs,
      X.SharedClaim K P X.paidSitesAll (X.selectedRule L) (releasedEdges C) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending \ X.openPairs, q i) +
        31/2 * X.openPairs.card + 58 * C.release.card := by
  have hp := N.collective_estimate hb hm X hi hr (released_blue_set N.optimal C)
    (X.pairFallback q) (by
      intro K P L i hu
      rw [pairFallback]
      split
      · exact X.shared_mark K P _ _ (X.selected_fallback N.optimal hi K P L hu) (by norm_num)
      rename_i hn
      exact H K P L i (mem_sdiff.mpr ⟨hu,hn⟩))
  rw [X.fallback_sum q] at hp
  linarith only [hp,(Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)]

end NormalBlocks
end
end Tuza

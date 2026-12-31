import Tuza.TailEstimate
import Tuza.UnsharedRibTotal

/-! # Revised and tails-protection estimates with synchronized grants -/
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


variable (q' : Fin (singleCount F) → ℝ)

theorem u_pending : X.uSites ⊆ X.claimPending := filter_subset _ _

theorem giant_u (hu : i ∈ X.claimPending) (H : X.GiantResidual i) : i ∈ X.uSites :=
  mem_filter.mpr ⟨hu,X.giant_long H⟩

include h hi

theorem sweep_u_revision (Z : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers Z.red Z.spoke)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q' i)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites → X.ClaimObstruction i →
      X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q' i)) :
    X.SweepJoint P K X.paidSitesAll (X.uSelected Z M)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice q' i) := by
  let A : Contract C := fun _ _ _ _ _ _ => False
  apply X.sweep_u_joint h hi K P A Z M _ (fun _ _ _ _ _ _ _ H => H)
  · intro i hi'
    rw [revisedPrice,ite_eq_left (X.u_pending hi')]
    exact ⟨fun _ _ _ _ _ H => H,hu i hi'⟩
  intro i hut hn
  apply X.direct_net K P _ _ A _ (fun _ _ _ _ _ H => H)
  rw [revisedPrice]
  split
  · rename_i hi'
    exact H i hi' hn (X.claim_obstruction h hi hi')
  exact X.claim_prices h hi P K Z hut

theorem sweep_u_tail (Z : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers Z.red Z.spoke)
    (hj : j ∈ X.claimPending) (hj' : j ∉ X.uSites)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q' i)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.TailClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q' i)) :
    X.SweepJoint P K X.paidSitesAll (X.uSelected Z M)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (fun i => q' i + X.dispCharge j i) i) := by
  apply X.sweep_u_joint h hi K P (X.dispContract j) Z M _ (fun _ _ _ _ _ _ _ H => H)
  · intro i hi'
    have hn : i ≠ j := fun he => hj' (he ▸ hi')
    rw [revisedPrice,ite_eq_left (X.u_pending hi'),dispCharge,ite_eq_right hn,add_zero]
    exact ⟨fun _ _ _ _ _ H => hn H.1,hu i hi'⟩
  intro i hut hiu
  rw [revisedPrice]
  split
  · rename_i hi'
    rw [← add_assoc]
    exact X.collect_tail h hi K P _ _
      (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hj))) (H i hi' hiu)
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

theorem sweep_u_revision_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.ClaimObstruction i → X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + ∑ i ∈ X.claimPending, q i := by
  have hp := N.sweep_u_total hb hm X hi hr (X.revisedPrice q)
    (fun K P L M => X.sweep_u_revision N.optimal hi K P q L M hu (H K P L))
  linarith only [hp,X.revision_cost N.optimal hi q]

theorem sweep_u_tail_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.TailClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 22 * X.reserveSites.card := by
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites
  case neg =>
    exact (N.sweep_u_revision_estimate hb hm X hi hr q hu
      (fun _ _ _ i hj hn => False.elim (hh ⟨i,hj,hn⟩))).trans
        (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj,hn⟩ := hh
  have hp := N.sweep_u_total hb hm X hi hr (X.revisedPrice (fun i => q i + X.dispCharge j i))
    (fun K P L M => X.sweep_u_tail N.optimal hi K P q L M hj hn hu (H K P L))
  have hc := X.revision_cost N.optimal hi (fun i => q i + X.dispCharge j i)
  rw [X.tail_charge_total q hj] at hc
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza

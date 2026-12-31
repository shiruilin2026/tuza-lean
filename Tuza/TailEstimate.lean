import Tuza.TailCollect

/-! # Total charge for the simultaneous protection of dispensable contacts -/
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

theorem tail_charge_total (hj : j ∈ X.claimPending) :
    (∑ i ∈ X.claimPending, (q' i + X.dispCharge j i)) =
      (∑ i ∈ X.claimPending, q' i) + 22 * X.reserveSites.card := by
  rw [sum_add_distrib]
  simp [dispCharge,hj]

include h hi

theorem tail_revision (Z : C.KLabels X.shortMembers) (hj : j ∈ X.claimPending)
   
    (H : ∀ i ∈ X.claimPending, X.TailClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q' i)) :
    X.NetJoint P K X.paidSitesAll (X.selectedRule Z)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (fun i => q' i + X.dispCharge j i) i) := by
  apply X.contracts_net_joint P K _ _ (X.dispContract j)
    (X.revisedPrice (fun i => q' i + X.dispCharge j i))
  intro i hut
  rw [revisedPrice]
  split
  · rename_i hi'
    rw [← add_assoc]
    exact X.collect_tail h hi K P _ _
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

theorem tail_estimate
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending,
      X.TailClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 22 * X.reserveSites.card := by
  by_cases hh : X.claimPending.Nonempty
  case neg =>
    exact (N.revision_estimate hb hm X hi hr q
      (fun _ _ _ i hu => False.elim (hh ⟨i,hu⟩))).trans
        (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj⟩ := hh
  have hp := N.net_total hb hm X hi hr (X.revisedPrice (fun i => q i + X.dispCharge j i))
    (fun K P L => X.tail_revision N.optimal hi K P q L hj (H K P L))
  have hc := X.revision_cost N.optimal hi (fun i => q i + X.dispCharge j i)
  rw [X.tail_charge_total q hj] at hc
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza

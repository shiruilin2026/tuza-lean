import Tuza.MultipleReserveMix

/-! # Ordinary and assisted comparisons after the additional priority refinement -/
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

theorem sweep_reserve_revision_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke),
      ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.ClaimObstruction i →
      X.NetClaim K P X.paidSitesAll (X.reserveSelected L N') (fun _ _ _ _ _ _ => False) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + ∑ i ∈ X.claimPending, q i := by
  let M : Contract C := fun _ _ _ _ _ _ => False
  have hp := N.sweep_reserve_total hb hm X hi hr (X.revisedPrice q) M (fun _ _ _ _ _ _ _ H => H)
    (by
      intro i hiu
      rw [revisedPrice,ite_eq_left (X.u_pending hiu)]
      exact ⟨fun _ _ _ _ _ H => H,hu i hiu⟩)
    (by
      intro i hut hn hx
      rw [revisedPrice,ite_eq_left hut]
      exact ⟨fun _ _ _ _ _ H => H,hd i hut hn hx⟩)
    (by
      intro K P L N' i hut hn hx
      rw [revisedPrice]
      split
      · rename_i hi'
        exact H K P L N' i hi' hn (fun hh => hx ⟨hi',hh⟩) (X.claim_obstruction N.optimal hi hi')
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ M (X.claim_prices N.optimal hi P K L hut) (fun _ _ _ _ _ H => H)))
  linarith only [hp,X.revision_cost N.optimal hi q]

theorem supply_reserve_estimate {E : Edges V} {R : SiteSet (B ∪ O)}
    (he : E ⊆ C.blue) (hR : R ⊆ X.doubleGivers)
    (he' : R.Nonempty → releasedEdges C ⊆ E)
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j))
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke),
      ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.Assisted K P X.paidSitesAll (X.reserveSelected L N') E i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + 17 * R.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + X.publicCost E R := by
  have hdis := X.double_disjoint N.optimal hi R hR
  let q' i := q i + X.publicCharge E R j i
  have hp := N.sweep_reserve_total hb hm X hi hr (X.supplyPrice R q')
    (X.giveContract E R j) (fun _ _ _ _ _ _ _ H => H)
    (by
      intro i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [supplyPrice,ite_eq_left (X.u_pending hiu),show q' i = q i + X.publicCharge E R j i from rfl, publicCharge,ite_eq_right hn,add_zero]
      exact ⟨X.public_empty E R hn (disjoint_left.mp hdis (X.u_pending hiu)),hu i hiu⟩)
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [supplyPrice,ite_eq_left hut,show q' i = q i + X.publicCharge E R j i from rfl, publicCharge,ite_eq_right hn,add_zero]
      exact ⟨X.public_empty E R hn (disjoint_left.mp hdis hut),hd i hut hiu hx⟩)
    (by
      intro K P L N' i hut hiu hx

      rw [supplyPrice]
      split
      · rename_i hn
        unfold q'
        rw [←add_assoc]
        exact X.public_assist N.optimal hi K P _ E R he hR (X.supply_out hj)
          (disjoint_left.mp hdis hn) (H K P L N' i hn hiu (fun hh => hx ⟨hn,hh⟩))
      rename_i hn
      have hm : i ≠ j := fun he => hn (he.symm ▸ hj)
      split
      · rename_i hi'
        exact X.public_double N.optimal hi K P _ E R (he' ⟨i,hi'⟩) hR (X.supply_out hj) hi' hm
      rename_i hi'
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
          (X.public_empty E R hm hi')))
  have hc := X.supply_balance N.optimal hi R q' hR
  have ht : (∑ i ∈ X.claimPending, q' i) =
      (∑ i ∈ X.claimPending, q i) + X.publicCost E R := by
    simp [q',publicCharge,sum_add_distrib,hj]
  rw [ht] at hc
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza


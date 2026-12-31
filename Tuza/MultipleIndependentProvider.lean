import Tuza.MultipleIndependentFund

/-! # Local provider costs for the second cover -/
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

theorem head_provider_exact (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.HeadPaid K P X.paidSitesAll (X.reserveSelected L N') true i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      1/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 67/4 * X.localProviders.card := by
  have hremote : X.remoteProviders = X.givers \ X.outsiders X.paidSitesAll := X.external_providers
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)
  case neg =>
    let M : Contract C := fun _ _ _ _ _ _ => False
    have hp := N.sweep_independent_total hb hm X hi hr (X.revisedPrice q) M (fun _ _ _ _ _ _ _ H => H)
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
        apply X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        apply X.direct_net K P _ _ M _ (fun _ _ _ _ _ H => H)
        rw [revisedPrice]
        split
        · rename_i hi'
          exact (hh ⟨i,hi',hn,fun hh => hx ⟨hi',hh⟩⟩).elim
        exact X.claim_prices N.optimal hi P K L hut)
    have h0 := X.revision_cost N.optimal hi q
    linarith only [hp,h0,Nat.cast_nonneg (α := ℝ) X.localProviders.card,
      Nat.cast_nonneg (α := ℝ) (X.givers \ X.outsiders X.paidSitesAll).card]
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hdis := X.provider_disjoint N.optimal hi
  have hp := N.sweep_independent_total hb hm X hi hr (X.regionalPrice (fun i => q i + X.remoteCharge j i))
    (X.remoteFund j) (fun _ _ _ _ _ _ _ H => H)
    (by
      intro i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [regionalPrice,ite_eq_left (X.u_pending hiu),remoteCharge,ite_eq_right hn,add_zero]
      exact ⟨X.remote_empty hn (disjoint_left.mp hdis (X.u_pending hiu)),hu i hiu⟩)
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [regionalPrice,ite_eq_left hut,remoteCharge,ite_eq_right hn,add_zero]
      exact ⟨X.remote_empty hn (disjoint_left.mp hdis hut),hd i hut hiu hx⟩)
    (by
      intro K P L N' i hut hiu hx
      rw [regionalPrice]
      split
      · rename_i hi'
        rw [← add_assoc]
        exact X.remote_assist N.optimal hi K P _ (X.supply_out hj) (disjoint_left.mp hdis hi')
          (H K P L N' i hi' hiu (fun hh => hx ⟨hi',hh⟩))
      rename_i hn
      have hij : i ≠ j := fun he => hn (he.symm ▸ hj)
      split
      · exact X.remote_local N.optimal hi K P _ (by assumption) hij
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
        (X.remote_empty hij (by assumption))))
  have hc := X.regional_balance N.optimal hi (fun i => q i + X.remoteCharge j i)
  have ht : (∑ i ∈ X.claimPending, (q i + X.remoteCharge j i)) =
      (∑ i ∈ X.claimPending, q i) + 18 * X.remoteProviders.card := by
    simp [remoteCharge,sum_add_distrib,hj]
  rw [ht] at hc
  rw [hremote] at hc
  linarith only [hp,hc]

theorem head_provider_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.HeadPaid K P X.paidSitesAll (X.reserveSelected L N') true i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      69/4 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 67/4 * X.givers.card := by
  have hh : (X.givers \ X.outsiders X.paidSitesAll).card + X.localProviders.card =
      X.givers.card := by
    rw [← X.external_providers]
    exact card_sdiff_add_card_eq_card (show X.localProviders ⊆ X.givers from inter_subset_left)
  have hv := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [Nat.cast_add] at hv
  linarith only [N.head_provider_exact hb hm X hi hr q hu hd H,hv]

end NormalBlocks
end
end Tuza

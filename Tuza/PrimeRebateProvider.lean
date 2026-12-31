import Tuza.PrimeRebateTeam
import Tuza.UnsharedFineProvider

/-! # The provider estimate with all basic heads paid directly at scarce sites -/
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

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

include h hi

theorem sweep_rebate_joint (q : Fin (singleCount F) → ℝ) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 2939/32 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 181/2 ≤ q i)
    (H : ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.RebateSweep K P X.paidSitesAll (X.reserveSelected L' N) M i (q i)) :
    X.RebateJoint P K X.paidSitesAll (X.reserveSelected L' N)
      (∑ i ∈ X.outsiders X.paidSitesAll, q i) := by
  apply X.contracts_rebate P K _ _ M q
  intro i hut
  by_cases hiu : i ∈ X.uSites
  · obtain ⟨hm,hq⟩ := hu i hiu
    apply X.rebate_of_fine
    exact X.sweep_fine_sub K P M L' N (X.fine_u_site h hi K P M L' N hiu hm hq)
  by_cases hx : i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)
  · obtain ⟨hm,hq⟩ := hd i hx.1 hiu hx.2
    apply X.rebate_of_fine
    apply X.fine_of_sweep
    exact X.sweep_outside h K P _ _ M hiu hs (X.reserve_costly_net h hi K P L' N hut M hx.2 hm hq)
  exact H i hut hiu hx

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

theorem sweep_rebate_network (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ K P (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke),
      X.RebateJoint P K X.paidSitesAll (X.reserveSelected L M) (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card +
      37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q +
      30 * C.scarceSites.card + 36 * X.primeFans.card := by
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨M⟩ := L'.group_exists
  have ht := N.rebate_estimate hb hm X hi hr X.paidSitesAll q (p := X.mainPrice + 30 * C.scarceSites.card + 36 * X.primeFans.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) X.all_sub
    (fun K P R => X.rebate_net N.optimal hi P K R L' M) (fun K P => Hq K P L' M)
  unfold ColorPlan.RegularIndex.mainPrice at ht
  rw [X.all_card,X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

open ColorPlan.RegularIndex

theorem sweep_rebate_total (q : Fin (singleCount (B ∪ O)) → ℝ) (M : Contract C) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 2939/32 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 181/2 ≤ q i)
    (H : ∀ K P (Z : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers Z.red Z.spoke),
      ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.RebateSweep K P X.paidSitesAll (X.reserveSelected Z N') M i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card + 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q +
      30 * C.scarceSites.card + 36 * X.primeFans.card :=
  N.sweep_rebate_network hb hm X hi hr q (fun K P L N' =>
    X.sweep_rebate_joint N.optimal hi K P M L N' q hs hu hd (H K P L N'))

theorem rebate_provider_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 2939/32 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 181/2 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.PrimePaid K P X.paidSitesAll (X.reserveSelected L N') i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      1/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 67/4 * X.localProviders.card +
       30 * C.scarceSites.card + 36 * X.primeFans.card := by
  have hremote : X.remoteProviders = X.givers \ X.outsiders X.paidSitesAll := X.external_providers
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)
  case neg =>
    have hp := N.head_fine_provider_exact hb hm X hi hr q hu hd
      (fun _ _ _ _ i hp hu he => (hh ⟨i,hp,hu,he⟩).elim)
    linarith only [hp,Nat.cast_nonneg (α := ℝ) C.scarceSites.card,
      Nat.cast_nonneg (α := ℝ) X.primeFans.card]
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hdis := X.provider_disjoint N.optimal hi
  have hp := N.sweep_rebate_total hb hm X hi hr (X.regionalPrice (fun i => q i + X.remoteCharge j i))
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
        exact X.rebate_assist N.optimal hi K P _ (X.supply_out hj) (disjoint_left.mp hdis hi') hiu
          (H K P L N' i hi' hiu (fun hh => hx ⟨hi',hh⟩))
      rename_i hn
      have hij : i ≠ j := fun he => hn (he.symm ▸ hj)
      apply X.rebate_of_fine
      apply X.fine_of_sweep
      apply X.sweep_outside N.optimal K P _ _ (X.remoteFund j) hiu (fun _ _ _ _ _ _ _ H => H)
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

end NormalBlocks
end
end Tuza

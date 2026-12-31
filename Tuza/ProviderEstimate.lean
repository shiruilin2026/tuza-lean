import Tuza.ProviderBalance
import Tuza.DuoGiverTotal
import Tuza.UnsharedGiverShort

/-! # The third cover includes all tail obligations and retains provider savings -/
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



include h hi

theorem provider (hu : i ∈ X.givers) : X.Provide K i := by
  by_cases hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card
  · exact X.provide_long h hi K hu hl
  push Not at hl
  obtain ⟨Y,hy,hq,hr⟩ := X.give_short h hi K hu (fun e he => by have := hl e he; omega)
  exact ⟨Y,hy.trans (by norm_num),hq,hr⟩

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

theorem provider_estimate {E : Edges V} (he : E ⊆ C.blue)
    (he' : releasedEdges C ⊆ E)
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j))
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, (if releasedEdges C ⊆ E then (329:ℝ)/4 else 371/4) ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke),
      ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.Assisted K P X.paidSitesAll (X.reserveSelected L N') E i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + 15/2 * X.givers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 58 * E.card := by
  let R := X.localProviders
  have hdis := X.provider_disjoint N.optimal hi
  let q' i := q i + X.providerCharge E j i
  have hp := N.sweep_reserve_cheap_total hb hm X hi hr (X.providerPrice R q')
    (X.giveContract E R j) (fun _ _ _ _ _ _ _ H => H)
    (by
      intro K P Z N' i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [providerPrice,ite_eq_left (X.u_pending hiu),show q' i = q i + X.providerCharge E j i from rfl, providerCharge,ite_eq_right hn,add_zero]
      exact X.sweep_u_given N.optimal hi K P Z N' hiu (X.supply_out hj)
        (X.public_empty E R hn (disjoint_left.mp hdis (X.u_pending hiu))) hn (hu i hiu))
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [providerPrice,ite_eq_left hut,show q' i = q i + X.providerCharge E j i from rfl, providerCharge,ite_eq_right hn,add_zero]
      exact ⟨X.public_empty E R hn (disjoint_left.mp hdis hut),hd i hut hiu hx⟩)
    (by
      intro K P L N' i hut hiu hx

      rw [providerPrice]
      split
      · rename_i hn
        unfold q'
        rw [←add_assoc]
        exact X.provider_assist N.optimal hi K P _ E he (X.supply_out hj)
          (disjoint_left.mp hdis hn) (H K P L N' i hn hiu (fun hh => hx ⟨hn,hh⟩))
      rename_i hn
      have hm : i ≠ j := fun he => hn (he.symm ▸ hj)
      split
      · rename_i hi'
        exact X.provider_net K P _ E R he'
          (X.provider N.optimal hi K (mem_inter.mp hi').1) (X.supply_out hj) hm
      rename_i hi'
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
          (X.public_empty E R hm hi')))
  have hc := X.provider_balance N.optimal hi q'
  have ht : (∑ i ∈ X.claimPending, q' i) =
      (∑ i ∈ X.claimPending, q i) + X.providerCost E := by
    simp [q',providerCharge,sum_add_distrib,hj]
  rw [ht] at hc
  unfold providerCost at hc
  have hh : (X.givers \ X.outsiders X.paidSitesAll).card + X.localProviders.card =
      X.givers.card := by
    rw [← X.external_providers]
    exact card_sdiff_add_card_eq_card (show X.localProviders ⊆ X.givers from inter_subset_left)
  have hv := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [Nat.cast_add] at hv
  change _ ≤ _ + X.balanceGap _ (X.providerPrice X.localProviders q') at hp
  linarith only [hp,hc,hv,Nat.cast_nonneg (α := ℝ) X.localProviders.card]

end NormalBlocks
end
end Tuza




import Tuza.BareEstimate
import Tuza.FlexEstimate
import Tuza.PrimeRebateProvider
import Tuza.UnsharedMaxRefund
import Tuza.UnsharedFineOnly

/-! # Separate payments for scarce sites, fans and regular sites -/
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

theorem rebate_sum {α β γ δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β + δ ≤ 1) (hg : 0 ≤ γ) (hbg : γ ≤ β)
    (z : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ i ∈ X.claimPending, ∃ a b d c, (1-α-β)*(a-86) + (β-γ)*(b-86) + γ*(d-86) + α*(c-86) -
        δ * (if i ∈ X.uSites then 2 else 0) ≤ z i ∧
      (i ∈ X.uSites → 2939/32 ≤ a ∧ 2939/32 ≤ b ∧ 2939/32 ≤ d ∧ 329/4 ≤ c) ∧
      (i ∉ X.uSites → C.DuoExpensive (X.entry i) → 181/2 ≤ a ∧ 181/2 ≤ b ∧ 181/2 ≤ d ∧ 181/2 ≤ c) ∧
      (i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) → X.FlexPrices i a b d c))
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (1/4 - 121/4*δ)*(X.sites.card : ℝ) + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, z i) +
      (18*β - 63/4*α - 5/4) * X.localProviders.card +
      (30*γ) * C.scarceSites.card + (36*γ) * X.primeFans.card +
      α * (44 * C.release.card) := by
  choose! a b d c hp hu hd hq using H
  have h₁ := N.flex_estimate hb hm X hi hr (fun i => a i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).1)
    (by
      intro K P Z N' i ht hn hx _
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').1)
  have h₅ := N.bare_estimate_flex hb hm X hi hr
    (fun i => (a i - 86) - (if i ∈ X.uSites then 2 else 0))
    (fun i hi' => by
      rw [ite_eq_left hi']
      linarith only [(hu i (X.u_pending hi') hi').1])
    (fun i ht hn hx => by rw [ite_eq_right hn,sub_zero,add_sub_cancel]; exact (hd i ht hn hx).1)
    (by
      intro K P Z N' i ht hn hx _
      rw [ite_eq_right hn,sub_zero,add_sub_cancel]
      exact (hq i ht hn hx K P Z N').1)
  rw [sum_sub_distrib (s := X.claimPending) (f := fun i => a i - 86)] at h₅
  have h₂ := N.head_fine_provider_exact hb hm X hi hr (fun i => b i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').2.1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.1)
    (by
      intro K P Z N' i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').2.1)

  have h₄ := N.rebate_provider_estimate hb hm X hi hr (fun i => d i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').2.2.1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.2.1)
    (by
      intro K P Z N' i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').2.2.1)

  have h₃ := N.provider_max_refund_estimate hb hm X hi hr (E := releasedEdges C)
    (released_blue_set N.optimal C) (Subset.refl _) hj hju hjd
    (fun i => c i - 86)
    (fun i hi' => by
      rw [add_sub_cancel,ite_eq_left (Subset.refl _)]
      exact (hu i (X.u_pending hi') hi').2.2.2)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.2.2)
    (by
      intro K P Z N' i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').2.2.2)
  have hv := sum_le_sum hp
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hv
  have hw := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-α-β-δ by linarith only [hx])
  have ht := (Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)
  have hu' := Nat.cast_nonneg (α := ℝ) (X.givers \ X.outsiders X.paidSitesAll).card
  linarith only [hw,mul_le_mul_of_nonneg_left h₅ hδ,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hbg),
    mul_le_mul_of_nonneg_left h₄ hg, mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left ht ha,hv,mul_nonneg hb' hu',mul_nonneg ha hu']

end NormalBlocks
end
end Tuza


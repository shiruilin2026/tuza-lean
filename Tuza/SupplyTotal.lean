import Tuza.SupplyCases

/-! # Combining the three global cover inequalities -/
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

theorem supply_sum {α β : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1)
    (z : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ i ∈ X.claimPending, X.SupplyMix i α β (z i))
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, z i) +
      (11*α + 11*β) * X.givers.card + (11*β - 28*α) * X.doubleGivers.card +
      α * (58 * C.release.card) := by
  unfold SupplyMix at H
  choose! a b c hp hu hd hq using H
  have h₁ := N.sweep_d_revision_estimate hb hm X hi hr (fun i => a i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).1)
    (by
      intro K P Z i ht hn hx _
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z).1)
  have h₂ := N.supply_estimate hb hm X hi hr (E := ∅) (R := ∅)
    (empty_subset _) (empty_subset _) (by simp) hj hju hjd (fun i => b i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').2.1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.1)
    (by
      intro K P Z i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z).2.1)

  have h₃ := N.supply_estimate hb hm X hi hr (E := releasedEdges C) (R := X.doubleGivers)
    (released_blue_set N.optimal C) (Subset.refl _) (fun _ => Subset.refl _) hj hju hjd
    (fun i => c i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').2.2)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.2)
    (by
      intro K P Z i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z).2.2)
  simp only [publicCost,card_empty,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero] at h₂ h₃
  have hv := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hv
  have hw := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-α-β by linarith only [hx])
  have ht := (Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)
  linarith only [hw,mul_le_mul_of_nonneg_left h₂ hb',mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left ht ha,hv]

end NormalBlocks
end
end Tuza

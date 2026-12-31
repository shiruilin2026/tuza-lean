import Tuza.MultipleReserveCollect

/-! # The signed comparison with a priority split at the remaining unmatched long contacts -/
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

theorem reserve_sum {α β : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1)
    (z : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ i ∈ X.claimPending, X.ReserveMix i α β (z i))
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, z i) +
      (11*α + 11*β) * X.givers.card + (11*β - 28*α) * X.doubleGivers.card +
      α * (58 * C.release.card) := by
  unfold ReserveMix at H
  choose! a b c hp hu hd hq using H
  have h₁ := N.sweep_reserve_revision_estimate hb hm X hi hr (fun i => a i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).1)
    (by
      intro K P Z N' i ht hn hx _
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').1)
  have h₂ := N.supply_reserve_estimate hb hm X hi hr (E := ∅) (R := ∅)
    (empty_subset _) (empty_subset _) (by simp) hj hju hjd (fun i => b i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').2.1)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.1)
    (by
      intro K P Z N' i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').2.1)

  have h₃ := N.supply_reserve_estimate hb hm X hi hr (E := releasedEdges C) (R := X.doubleGivers)
    (released_blue_set N.optimal C) (Subset.refl _) (fun _ => Subset.refl _) hj hju hjd
    (fun i => c i - 86)
    (fun i hi' => by rw [add_sub_cancel]; exact (hu i (X.u_pending hi') hi').2.2)
    (fun i ht hn hx => by rw [add_sub_cancel]; exact (hd i ht hn hx).2.2)
    (by
      intro K P Z N' i ht hn hx
      rw [add_sub_cancel]
      exact (hq i ht hn hx K P Z N').2.2)
  simp only [publicCost,card_empty,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero] at h₂ h₃
  have hv := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hv
  have hw := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-α-β by linarith only [hx])
  have ht := (Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)
  linarith only [hw,mul_le_mul_of_nonneg_left h₂ hb',mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left ht ha,hv]

theorem reserve_comparison {α β z y : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1)
    (hz : 27/4 ≤ z) (hy : 0 ≤ y) (hy' : y ≤ z)
    (hc : α * 58 ≤ z) (hg : 11*α + 11*β ≤ z) (hd : 22*β - 17*α ≤ z)
    (H : ∀ i ∈ X.claimPending, X.ReserveMix i α β (z + if i ∈ X.matchedSites then y else 0)) :
    (160 + 2*z) * (coveringNumber G : ℝ) + (128 + 6*z) * (deficit (triangles G) : ℝ) ≤
      (392 + 6*z) * (packingNumber G : ℝ) := by
  have hz' : 0 ≤ z := hy.trans hy'
  have hpre := N.release_prelim hb hm hi
  rw [← X.reserve_count N.optimal hi] at hpre
  have he := (Nat.cast_le (α := ℝ)).mpr hpre
  push_cast at he
  have hv := mul_le_mul_of_nonneg_left he hz'
  suffices hw : 160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + z * (X.reserveSites.card + X.claimPending.card + (C.release.card : ℝ)) by
    linarith only [hw,hv, Nat.cast_nonneg (α := ℝ) X.sites.card,
      Nat.cast_nonneg (α := ℝ) X.moveSites.card, Nat.cast_nonneg (α := ℝ) X.fanMembers.card]
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)
  case neg =>
    have h₀ := N.sweep_d_revision_estimate hb hm X hi hr (fun _ => z)
      (fun _ _ => by linarith only [hz]) (fun _ _ _ _ => by linarith only [hz])
      (fun _ _ _ i hj hn hm => False.elim (hh ⟨i,hj,hn,hm⟩))
    rw [sum_const,nsmul_eq_mul] at h₀
    linarith only [h₀, mul_nonneg hz' (Nat.cast_nonneg (α := ℝ) X.reserveSites.card),
      mul_nonneg hz' (Nat.cast_nonneg (α := ℝ) C.release.card)]
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hw := N.reserve_sum hb hm X hi hr ha hb' hx
    (fun i => z + if i ∈ X.matchedSites then y else 0) H hj hju hjd

  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hw
  have hs : X.givers ⊆ X.crossedReserve := by
    intro i hi'
    obtain ⟨hr,_,T,f,k,_,_,hd⟩ := mem_filter.mp hi'
    exact mem_inter.mpr ⟨hr,X.crossed_of_disp N.optimal hi hd⟩
  have hm' : (X.claimPending.filter (· ∈ X.matchedSites)).card + X.givers.card ≤
      X.reserveSites.card := by
    refine le_trans (Nat.add_le_add ?_ (card_le_card hs)) (X.reserve_matched_count N.optimal hi)
    exact card_le_card fun i h => (mem_filter.mp h).2
  have hc' := (Nat.cast_le (α := ℝ)).mpr hm'
  push_cast at hc'
  have hd' := (Nat.cast_le (α := ℝ)).mpr (card_le_card X.double_sub)
  linarith only [hw, mul_le_mul_of_nonneg_left hc' hz',
    mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α := ℝ) (X.claimPending.filter (· ∈ X.matchedSites)).card),
    mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) X.doubleGivers.card),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) C.release.card)]

end NormalBlocks
end
end Tuza


import Tuza.FineComparison

/-! # Counting released books and singles directly in the normalized optimum -/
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



omit N hb hm hi hr in
theorem group_capacity (C : ColorPlan G F) :
    singleCount F + C.release.card ≤ F.card := by
  have hs : C.release ⊆ books F := by
    intro f hf
    obtain ⟨ha,hc⟩ := mem_filter.mp (C.ordinary hf)
    exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hc⟩
  exact (Nat.add_le_add_left (card_le_card hs) _).trans (singleCount_add F).le

omit hb hm hi hr in
theorem group_capacity_deficit :
    singleCount (B ∪ O) + C.release.card + deficit (triangles G) ≤ packingNumber G := by
  have hs := group_capacity C
  rw [deficit_eq N.optimal]
  have hp := N.optimal.feasible.card_le_nu (triangles_triple G)
  unfold packingNumber at *
  omega

variable [Nonempty V]
open ColorPlan.RegularIndex

theorem counted_comparison {α β z y : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1) (hab : α ≤ β)
    (hz : 21/4 ≤ z) (hu : 27/4 - 21/2 * α ≤ z) (hy : 0 ≤ y) (hy' : y ≤ z)
    (hc : α * 44 ≤ z) (hg : 18*β - 27/2*α ≤ z)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤
        z + (if i ∈ X.matchedSites then y else 0) ∧ X.HeadPrices i a b c) :
    160 * (coveringNumber G : ℝ) + (128 + z) * (deficit (triangles G) : ℝ) ≤
      (392 + z) * (packingNumber G : ℝ) := by
  have hz' : 0 ≤ z := hy.trans hy'
  have hpre := N.group_capacity_deficit (C := C)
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
    exact N.refund_u_only hb hm X hi hr ha (by linarith only [hx,hb']) hz hu
      (by rw [mul_comm]; exact hc) hh
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hw := N.fine_sum hb hm X hi hr ha hb' hx hab
    (fun i => z + if i ∈ X.matchedSites then y else 0)
    (by
      intro i ht
      have hnon : 0 ≤ (if i ∈ X.matchedSites then y else 0) := by split <;> simp [hy]
      by_cases hiu : i ∈ X.uSites
      · exact ⟨371/4,371/4,329/4,by linarith only [hu,hnon],by norm_num,
          fun h => False.elim (h hiu),fun h => False.elim (h hiu)⟩
      by_cases he : C.DuoExpensive (X.entry i)
      · exact ⟨365/4,365/4,365/4,by linarith only [hz,hnon],fun h => False.elim (hiu h),
          by norm_num,fun _ h => False.elim (h he)⟩
      obtain ⟨a,b,c,hp,hq⟩ := H i ht hiu he
      exact ⟨a,b,c,hp,fun h => False.elim (hiu h),fun _ h => False.elim (he h),fun _ _ => hq⟩)
    hj hju hjd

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
  linarith only [hw, mul_le_mul_of_nonneg_left hc' hz',
    mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α := ℝ) (X.claimPending.filter (· ∈ X.matchedSites)).card),
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) X.givers.card),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) C.release.card)]

end NormalBlocks
end
end Tuza







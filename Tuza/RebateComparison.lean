import Tuza.FiveOnly
import Tuza.RebateSum

/-! # Comparison with three disjoint parts of the regular reserve -/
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

theorem rebate_gap {α β γ δ z y : ℝ}
    (hδ : 0 ≤ δ) (hreg : 121/4*δ - 1/4 ≤ z) (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β + δ ≤ 1) (hr' : 0 ≤ γ) (hbg : γ ≤ β)
    (hz : 9/2 ≤ z) (hu : 187/32 - 307/32 * α - 2*δ ≤ z) (hy : 0 ≤ y) (hy' : y + 30*γ ≤ z) (hfan : 36*γ ≤ z)
    (hc : α * 44 ≤ z) (hg : 18*β - 63/4*α - 5/4 ≤ z)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      ∃ a b d c, (1-α-β)*(a-86) + (β-γ)*(b-86) + γ*(d-86) + α*(c-86) ≤
        z + (if i ∈ X.matchedSites then y else 0) ∧ X.FlexPrices i a b d c) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + z * (X.reserveSites.card + X.claimPending.card + (C.release.card : ℝ)) := by
  have hz' : 0 ≤ z := by linarith only [hz]
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)
  case neg =>
    exact N.five_only hb hm X hi hr hδ hreg ha (by linarith only [hx,hb']) hz hu
      (by rw [mul_comm]; exact hc) hh
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hw := N.rebate_sum hb hm X hi hr hδ ha hb' hx hr' hbg
    (fun i => z + if i ∈ X.matchedSites then y else 0)
    (by
      intro i ht
      have hnon : 0 ≤ (if i ∈ X.matchedSites then y else 0) := by split <;> simp [hy]
      by_cases hiu : i ∈ X.uSites
      · exact ⟨2939/32,2939/32,2939/32,329/4,by rw [ite_eq_left hiu]; linarith only [hu,hnon],by norm_num,
          fun h => False.elim (h hiu),fun h => False.elim (h hiu)⟩
      by_cases he : C.DuoExpensive (X.entry i)
      · exact ⟨181/2,181/2,181/2,181/2,by rw [ite_eq_right hiu]; linarith only [hz,hnon],fun h => False.elim (hiu h),
          by norm_num,fun _ h => False.elim (h he)⟩
      obtain ⟨a,b,d,c,hp,hq⟩ := H i ht hiu he
      exact ⟨a,b,d,c,by rw [ite_eq_right hiu,mul_zero,sub_zero]; exact hp,fun h => False.elim (hiu h),fun _ h => False.elim (he h),fun _ _ => hq⟩)
    hj hju hjd

  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hw
  have hm' : (X.claimPending.filter (· ∈ X.matchedSites)).card ≤ C.scarceSites.card :=
    (card_le_card (show X.claimPending.filter (· ∈ X.matchedSites) ⊆
      X.matchedSites from fun i h => (mem_filter.mp h).2)).trans (X.matched_scarce_count N.optimal hi)
  have hmat := (Nat.cast_le (α := ℝ)).mpr hm'
  have htot := (Nat.cast_le (α := ℝ)).mpr (X.prime_reserve_count N.optimal hi)
  push_cast at htot
  have hres := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card X.givers_sub)
  rw [Nat.cast_add] at hres
  have hpriv := (Nat.cast_le (α := ℝ)).mpr (card_le_card
    (show X.localProviders ⊆ X.givers from inter_subset_left))
  linarith only [hw,congrArg (z * ·) hres,
    mul_le_mul_of_nonneg_left hmat hy,
    mul_le_mul_of_nonneg_right hreg (Nat.cast_nonneg (α := ℝ) X.sites.card),
    mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α := ℝ) C.scarceSites.card),
    mul_le_mul_of_nonneg_right hfan (Nat.cast_nonneg (α := ℝ) X.primeFans.card),
    mul_le_mul_of_nonneg_left htot hz',
    mul_le_mul_of_nonneg_left hpriv hz',
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) X.localProviders.card),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) C.release.card)]

theorem rebate_comparison {α β γ δ z y : ℝ}
    (hδ : 0 ≤ δ) (hreg : 121/4*δ - 1/4 ≤ z) (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β + δ ≤ 1) (hr' : 0 ≤ γ) (hbg : γ ≤ β)
    (hz : 9/2 ≤ z) (hu : 187/32 - 307/32 * α - 2*δ ≤ z) (hy : 0 ≤ y) (hy' : y + 30*γ ≤ z) (hfan : 36*γ ≤ z)
    (hc : α * 44 ≤ z) (hg : 18*β - 63/4*α - 5/4 ≤ z)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      ∃ a b d c, (1-α-β)*(a-86) + (β-γ)*(b-86) + γ*(d-86) + α*(c-86) ≤
        z + (if i ∈ X.matchedSites then y else 0) ∧ X.FlexPrices i a b d c) :
    160 * (coveringNumber G : ℝ) + (128 + z) * (deficit (triangles G) : ℝ) ≤
      (392 + z) * (packingNumber G : ℝ) := by
  have hz' : 0 ≤ z := by linarith only [hy,hy',hr']
  have hpre := N.group_capacity_deficit (C := C)
  rw [← X.reserve_count N.optimal hi] at hpre
  have he := (Nat.cast_le (α := ℝ)).mpr hpre
  push_cast at he
  have hv := mul_le_mul_of_nonneg_left he hz'
  have hw := N.rebate_gap hb hm X hi hr hδ hreg ha hb' hx hr' hbg hz hu hy hy' hfan hc hg H
  linarith only [hw,hv,Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

end NormalBlocks
end
end Tuza

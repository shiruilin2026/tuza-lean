import Tuza.LocalParity
import Tuza.FanMoveBudget

/-! # Locality at the direct price and aggregation over fan classes

Each ordinary direct charge uses the smaller of the Hall and demand
prices. Repeated fans take one common red term per class. -/

namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q L M : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem Tests.demand_local (A : C.Tests e T) : Cut.Reads 7 (onDemand e T) := by
  classical
  by_cases ht : 5 < T.card
  · obtain ⟨W, hw, h⟩ := Cut.Reads.same e
    exact ⟨W, hw.trans (by decide), fun c t hx => by simp [onDemand, ht, h c t hx]⟩
  obtain ⟨W, hw, h⟩ := tests_local_bits A
  exact ⟨W, by omega, fun c t hx => by simp [onDemand, (h c t hx).1, (h c t hx).2]⟩

namespace RegularIndex
include h
theorem direct_local (i : Fin (singleCount F)) :
    X.LocalPay {i} (X.directCost i : ℝ) 7 3 := by
  let S := X.entry i
  let P := fun e => onDemand e (C.partners S e true)
  have hS := X.entry_single i
  have hT := (h.feasible.valid _ hS).subset (mem_singleton_self _)
  have hl : Cut.Counts 7 3 (C.direct S true)
      (fun c => ∑ e ∈ S, ((P e c).card : ℝ)) := by
    have hh : S.card = 3 := triangles_triple G _ hT
    refine (Cut.Counts.purchases S P ?_).relax le_rfl (by simp [hh])
    exact fun _ _ => (Tests.demand_local partner_tests).map Finset.card
  refine ⟨C.direct S, _, ?_, hl, ?_⟩
  · intro K b σ c j hj T e k I hd hn
    obtain rfl := mem_singleton.mp hj
    exact direct_hits h.feasible I hd hn
  have hh : (𝔼 c, ∑ e ∈ S, ((P e c).card : ℚ)) ≤
      ∑ e ∈ S, rate (C.partners S e true).card := by
    rw [expect_sum_comm]
    exact sum_le_sum (fun e he => onDemand_mean partner_tests h.feasible
      (triangle_subset_edges G hT he))
  have all : 72 * (𝔼 c, ∑ e ∈ S, ((P e c).card : ℚ)) +
      44 * (𝔼 c, ((C.direct S false c).card : ℚ)) ≤ X.directCost i :=
    add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num))
      (mul_le_mul_of_nonneg_left (direct_mean h.feasible hS false) (by norm_num))
  simpa [Fintype.expect_eq_sum_div_card] using (Rat.cast_le (K := ℝ)).mpr all

include hi

theorem lower_local (i : Fin (singleCount F)) :
    X.LocalPay {i} (X.directPrice i) 7 3 := by
  unfold directPrice
  rcases le_total 116 (X.directCost i : ℝ) with hle|hle
  · rw [min_eq_left hle]
    exact (X.ordinary_local h hi {i}).weaken (by simp) (by decide) (by simp)
  rw [min_eq_right hle]
  exact X.direct_local h i

theorem grouped_local :
    X.LocalPay X.groupedFans (86 * X.groupedFans.card) 7 (3 * X.groupedFans.card) := by
  rw [X.grouped_count h, Nat.cast_sum, mul_sum, mul_sum]
  apply X.pay_local_many
  intro r hr
  have hn := (mem_filter.mp hr).2
  have HH (i) (hI : i ∈ X.fanClass r) := X.in_class.mp hI
  let L (i) := if hI : i ∈ X.fanClass r then (HH i hI).choose else r
  have hv := X.repeated_local h hi (r := r) L
    (fun i hI => by simpa [L, hI] using (HH i hI).choose_spec) hn
  exact hv.weaken le_rfl (by decide)
    (by linarith only [show (2:ℝ) ≤ (X.fanClass r).card by exact_mod_cast hn])

theorem further_local :
    X.LocalPay X.exceptMoves (86 * X.exceptMoves.card + X.furtherGap) 7
      (3 * X.exceptMoves.card) := by
  classical
  have H := X.pay_local_many X.further (fun i => {i}) X.directPrice (fun _ => 3)
    (fun i _ => X.lower_local h hi i)
  have eq : X.further.biUnion (fun i => {i}) = X.further := by ext; simp
  rw [eq] at H
  have hc := (X.grouped_local h hi).union H
  have hsub : X.groupedFans ⊆ X.exceptMoves := fun _ hs =>
    mem_sdiff.mpr ⟨X.grouped_remaining h hi hs, fun hg =>
      (mem_sdiff.mp (mem_filter.mp hg).1).2 hs⟩
  have heq : X.further = X.exceptMoves \ X.groupedFans := by
    ext i
    simp only [further, otherSites, exceptMoves, mem_sdiff]
    tauto
  rw [heq, union_sdiff_self_eq_union, union_eq_right.mpr hsub] at hc
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add] at count
  refine hc.weaken ?_ (by decide) ?_
  · simp only [furtherGap, heq, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [count]
  simp only [sum_const, nsmul_eq_mul]
  linarith only [count]

end RegularIndex
end
end Tuza.ColorPlan

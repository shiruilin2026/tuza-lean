import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Threshold rounding at regular singles (§12)

A finite grid suffices to round arbitrary real-valued fractional weights.
The grid error in the total cost can be made smaller than the distance to
the next larger integer. No measure space or optimality assumption is needed
for the rounding step. LP duality and the structural omission argument
remain separate inputs.
-/

namespace Tuza.Credits
open Finset

noncomputable section
variable {S E : Type*} [Fintype S] [Fintype E]

private def retained (D : ℕ) (y : S → ℝ) (k : ℕ) : Finset S :=
  univ.filter fun s => (D : ℝ) ≤ D * y s + k

private def purchased (D : ℕ) (w : E → ℝ) (k : ℕ) : Finset E :=
  univ.filter fun e => (k : ℝ) < D * (2 * w e)

private theorem retained_sum (D : ℕ) (y : S → ℝ) :
    (∑ k ∈ range D, (retained D y k).card) ≤ ∑ s, ⌈D * y s⌉₊ := by
  unfold retained
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← card_filter, ← card_range ⌈D * y s⌉₊]
  apply card_le_card_of_injOn (fun k => D - 1 - k)
  · intro k hk
    obtain ⟨hk, hp⟩ := mem_filter.mp hk
    have hc : D ≤ ⌈D * y s⌉₊ + k := by
      exact_mod_cast hp.trans (add_le_add_left (Nat.le_ceil _) _)
    rw [mem_coe, mem_range]
    rw [mem_range] at hk
    dsimp
    omega
  · intro i hi j hj hij
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    dsimp at hij
    omega

private theorem purchased_sum (D : ℕ) (w : E → ℝ) :
    (∑ k ∈ range D, (purchased D w k).card) ≤ ∑ e, ⌈D * (2 * w e)⌉₊ := by
  unfold purchased
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [← card_filter, ← card_range ⌈D * (2 * w e)⌉₊]
  refine card_le_card fun k hk => mem_range.mpr ?_
  exact_mod_cast (mem_filter.mp hk).2.trans_le (Nat.le_ceil _)

private theorem sum_ceil (D : ℕ) (y : S → ℝ) (hy : ∀ s, 0 ≤ y s) :
    ((∑ s, ⌈D * y s⌉₊ : ℕ) : ℝ) ≤ D * (∑ s, y s) + Fintype.card S := by
  push_cast
  calc
    _ ≤ ∑ s, ((D : ℝ) * y s + 1) := sum_le_sum fun s _ =>
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hy s))).le
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp

/-- A common threshold gives an integral plan for all feasible triples.
The first set consists of retained unused edges, indexed by singles.
The second set consists of purchased spokes. -/
theorem omission_rounding (y : S → ℝ) (w : E → ℝ)
    (hy : ∀ s, 0 ≤ y s) (hw : ∀ e, 0 ≤ w e) :
    ∃ A : Finset S, ∃ B : Finset E,
      (A.card : ℝ) + B.card ≤ (∑ s, y s) + 2 * ∑ e, w e ∧
      ∀ s e f, 1 ≤ y s + w e + w f → s ∈ A ∨ e ∈ B ∨ f ∈ B := by
  let cost := (∑ s, y s) + 2 * ∑ e, w e
  let size := (Fintype.card S : ℝ) + Fintype.card E
  have hy' : 0 ≤ ∑ s, y s := sum_nonneg fun s _ => hy s
  have hw' : 0 ≤ ∑ e, w e := sum_nonneg fun e _ => hw e
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hgap : 0 < (⌊cost⌋₊ : ℝ) + 1 - cost := sub_pos.mpr (Nat.lt_floor_add_one cost)
  obtain ⟨D,hD⟩ := exists_nat_gt (size / ((⌊cost⌋₊ : ℝ) + 1 - cost))
  have hD' : 0 < (D : ℝ) := (div_nonneg (by unfold size; positivity) hgap.le).trans_lt hD
  have hgap' := (div_lt_iff₀ hgap).mp hD
  let total (k : ℕ) := (retained D y k).card + (purchased D w k).card
  obtain ⟨k,_,hmin⟩ := (range D).exists_min_image total
    ⟨0, mem_range.mpr (by exact_mod_cast hD')⟩
  have hsum : D * total k ≤ (∑ s, ⌈D * y s⌉₊) + ∑ e, ⌈D * (2 * w e)⌉₊ := by
    calc
      _ = ∑ _i ∈ range D, total k := by simp
      _ ≤ ∑ i ∈ range D, total i := sum_le_sum hmin
      _ ≤ _ := by
        unfold total
        rw [sum_add_distrib]
        exact Nat.add_le_add (retained_sum D y) (purchased_sum D w)
  have hsum' := (Nat.cast_le (α := ℝ)).mpr hsum
  rw [Nat.cast_add, Nat.cast_mul] at hsum'
  have hyD := sum_ceil D y hy
  have hwD := sum_ceil D (fun e => 2 * w e) (fun e => mul_nonneg (by norm_num) (hw e))
  rw [← mul_sum] at hwD
  have hbound : (total k : ℝ) < (⌊cost⌋₊ : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_left _ hD'.le
    have hle : D * (total k : ℝ) ≤ D * cost + size := by
      unfold size cost
      linarith only [hsum', hyD, hwD]
    linarith only [hle, hgap']
  have hcard : total k ≤ ⌊cost⌋₊ := Nat.le_of_lt_succ (by exact_mod_cast hbound)
  refine ⟨retained D y k, purchased D w k, ?_, ?_⟩
  · have hfinal := ((Nat.cast_le (α := ℝ)).mpr hcard).trans (Nat.floor_le hcost)
    simpa [total, cost] using hfinal
  · intro s e f h
    simp only [retained, purchased, mem_filter, mem_univ, true_and]
    by_contra! hn
    linarith only [mul_le_mul_of_nonneg_left h hD'.le, hn.1, hn.2.1, hn.2.2]

/-- Once the primal and dual objective values agree, there is a deterministic
omission plan with enough net saving to issue 44(1 − 2xₛ) to every single.
The plan handles precisely the surviving choices described by `R`. -/
theorem omission_saving (R : S → E → E → Prop) (y : S → ℝ) (w : E → ℝ) (x : S → ℝ)
    (hy : ∀ s, 0 ≤ y s) (hw : ∀ e, 0 ≤ w e)
    (hR : ∀ s e f, R s e f → 1 ≤ y s + w e + w f)
    (heq : (∑ s, y s) / 2 + (∑ e, w e) = ∑ s, x s) :
    ∃ omitSet : Finset S, ∃ buy : Finset E,
      (∑ s, 44 * (1 - 2 * x s)) ≤ 44 * ((omitSet.card : ℝ) - buy.card) ∧
      ∀ s ∈ omitSet, ∀ e f, R s e f → e ∈ buy ∨ f ∈ buy := by
  classical
  obtain ⟨A,B,hcost,hcover⟩ := omission_rounding y w hy hw
  refine ⟨univ \ A, B, ?_, ?_⟩
  · have hsize : ((univ \ A).card : ℝ) + A.card = Fintype.card S := by
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ A)).trans card_univ
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    linarith
  · intro s hs e f hr
    exact (hcover s e f (hR s e f hr)).resolve_left (mem_sdiff.mp hs).2

end
end Tuza.Credits

import Tuza.CreditsLedger
import Mathlib.Data.Fintype.Pi

/-!
# Independent enabling and the conditional degree estimate (§12)

The enabling bits use the dual masses, independently of the vertex colors.
A single's conditional mean degree is a sum of neighbor enabling
probabilities. The capacity estimates apply once its neighbor choices are
known to use the relevant spokes.
-/

namespace Tuza.Credits.RegularPlan
open Finset
noncomputable section

variable {S E R : Type*} [Fintype S] [DecidableEq S] [DecidableEq E] [Fintype R]
  {owner : R → S} {e f : R → E} (P : RegularPlan owner e f)

/-- Probability of the entire enabling vector. -/
def law (x : S → Bool) : ℝ := ∏ i, if x i then P.p i else 1 - P.p i

theorem law_nonneg (x : S → Bool) : 0 ≤ P.law x := by
  unfold law
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact (P.p_bounds i).1
  exact sub_nonneg.mpr (P.p_bounds i).2

theorem factorization (v : S → Bool → ℝ) :
    (∑ x : S → Bool, P.law x * ∏ i, v i (x i)) =
      ∏ i, (P.p i * v i true + (1 - P.p i) * v i false) := by
  let w (i : S) (b : Bool) := (if b then P.p i else 1 - P.p i) * v i b
  rw [show (∏ i, (P.p i * v i true + (1 - P.p i) * v i false)) =
      ∏ i, ∑ b, w i b by simp [w]]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => (prod_mul_distrib).symm

theorem law_total : (∑ x : S → Bool, P.law x) = 1 := by
  simpa using P.factorization (fun _ _ => 1)

private def test (s i : S) (b : Bool) : ℝ :=
  if i = s then (if b then 1 else 0) else 1

private theorem single_test (s : S) (x : S → Bool) :
    (∏ i, test s i (x i)) = if x s then 1 else 0 := by
  simp [test]

private theorem test_mean (s i : S) :
    P.p i * test s i true + (1 - P.p i) * test s i false =
      if i = s then P.p i else 1 := by
  by_cases hi : i = s <;> simp [test, hi]

theorem marginal (s : S) :
    (∑ x : S → Bool, P.law x * (if x s then 1 else 0)) = P.p s := by
  have h := P.factorization (test s)
  simp_rw [single_test, P.test_mean] at h
  simpa using h

theorem joint (s t : S) (hne : s ≠ t) :
    (∑ x : S → Bool, P.law x * ((if x s then 1 else 0) * (if x t then 1 else 0))) =
      P.p s * P.p t := by
  have h := P.factorization (fun i b => test s i b * test t i b)
  have htest (i : S) :
      P.p i * (test s i true * test t i true) +
        (1 - P.p i) * (test s i false * test t i false) =
        (if i = s then P.p i else 1) * (if i = t then P.p i else 1) := by
    by_cases his : i = s
    · simp [test, his, hne]
    by_cases hit : i = t
    · simp [test, hit, hne.symm]
    simp [test, his, hit]
  simp_rw [htest, prod_mul_distrib, single_test] at h
  simpa using h

/-- Expected number of enabled neighbors, conditional on enabling s. -/
theorem expected_neighbors (s : S) (N : Finset S) (hs : s ∉ N) (hp : 0 < P.p s) :
    (∑ x : S → Bool, P.law x * (if x s then 1 else 0) / P.p s *
        ((N.filter fun t => x t).card : ℝ)) = ∑ t ∈ N, P.p t := by
  have he (x : S → Bool) :
      ((N.filter fun t => x t).card : ℝ) = ∑ t ∈ N, if x t then 1 else 0 := by
    rw [sum_boole]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hst : s ≠ t := (ne_of_mem_of_not_mem ht hs).symm
  simp_rw [div_mul_eq_mul_div, mul_assoc, div_eq_mul_inv]
  rw [← sum_mul, P.joint s t hst]
  field_simp

/-- The two capacity arguments in the degree calculation. The second
reserves two spoke incidences for each choice at the local single. -/
inductive SpokeEstimate (owner : R → S) (e f : R → E) (s : S) (N : Finset S)
    (K : ℚ) : Prop where
  | cover (T : Finset E) (size : 2 * (T.card : ℚ) ≤ K)
      (hit : ∀ r, owner r ∈ N → e r ∈ T ∨ f r ∈ T)
  | reserve (T : Finset E) (size : 2 * (T.card : ℚ) - 2 ≤ K)
      (hit : ∀ r, owner r ∈ N → e r ∈ T ∨ f r ∈ T)
      (own : ∀ r, owner r = s → e r ∈ T ∧ f r ∈ T)

theorem degree_estimate (s : S) (N : Finset S) (hs : s ∉ N) {K : ℚ}
    (h : SpokeEstimate owner e f s N K) :
    (∑ t ∈ N, P.p t) ≤ (K : ℝ) + 2 * (1 - P.p s) := by
  cases h with
  | cover T size hit =>
    have hk := (Rat.cast_le (K := ℝ)).mpr size
    push_cast at hk
    linarith only [P.neighbor_bound N T hit, (P.p_bounds s).2, hk]
  | reserve T size hit own =>
    have hk := (Rat.cast_le (K := ℝ)).mpr size
    push_cast at hk
    linarith only [P.reserved_bound s N T hs hit own, hk]

/-- Build a ledger distribution directly from the independent enabling
law and the observed degree and request counts. Outcomes on disabled
assignments have weight zero. -/
theorem conditional_mix (s : S) (N : Finset S) (hs : s ∉ N) (hp : 0 < P.p s)
    (a b : Row) (K γ : ℚ) (o : (S → Bool) → Outcome)
    (valid : ∀ x, Admissible a b K γ (o x).i')
    (counts : ∀ x : S → Bool, x s = true →
      (o x).i + (o x).i' = (N.filter fun t => x t).card) :
    let w := fun x : S → Bool => P.law x * (if x s then 1 else 0) / P.p s
    ∃ M : Mix, M.K = K ∧ M.degree = (∑ t ∈ N, P.p t) ∧
      M.gain = (∑ x : S → Bool, w x * (o x).gain a b) ∧
      M.requests = (∑ x : S → Bool, w x * (o x).requests) := by
  intro w
  let n := Fintype.card (S → Bool) - 1
  have hcard : Fintype.card (S → Bool) = n + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  let φ := (Fintype.equivFinOfCardEq hcard).symm
  have hn (i : Fin (n + 1)) : 0 ≤ w (φ i) :=
    div_nonneg (mul_nonneg (P.law_nonneg _) (by split_ifs <;> norm_num)) hp.le
  have ht : (∑ i, w (φ i)) = 1 := by
    rw [Equiv.sum_comp φ w]
    unfold w
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, P.marginal, mul_inv_cancel₀ hp.ne']
  let M : Mix := ⟨a,b,K,γ,n,fun i => w (φ i),fun i => o (φ i),hn,ht,fun i => valid _⟩
  refine ⟨M,rfl,?_,?_,?_⟩
  · change (∑ i, w (φ i) * (o (φ i)).degree) = _
    rw [Equiv.sum_comp φ (fun x => w x * (o x).degree), ← P.expected_neighbors s N hs hp]
    refine sum_congr rfl fun x _ => ?_
    cases hx : x s with
    | false => simp [w, hx]
    | true =>
      have he : (o x).degree = ((N.filter fun t => x t).card : ℝ) := by
        unfold Outcome.degree
        exact_mod_cast counts x hx
      simp [he, w, hx]
  · exact Equiv.sum_comp φ (fun x => w x * (o x).gain a b)
  · exact Equiv.sum_comp φ (fun x => w x * (o x).requests)

/-- The regular ledger inequality for an arbitrary outcome table on the
actual enabling vectors. Only the incidence and degree hypotheses refer
to the graph. The indicator restricts both sums to enabled outcomes. -/
theorem regular_average (s : S) (N : Finset S) (hs : s ∉ N)
    (a b : Row) (K γ : ℚ) (o : (S → Bool) → Outcome)
    (valid : ∀ x, Admissible a b K γ (o x).i')
    (counts : ∀ x : S → Bool, x s = true →
      (o x).i + (o x).i' = (N.filter fun t => x t).card)
    (meet : 0 < P.p s → SpokeEstimate owner e f s N K) :
    let avg := fun v : (S → Bool) → ℝ =>
      ∑ x : S → Bool, P.law x * (if x s then 1 else 0) * v x
    116 - avg (fun x => (o x).gain a b) + 1/4 ≤
      86 + 44 * (1 - P.p s) + avg (fun x => (o x).requests) := by
  intro avg
  obtain ⟨hp, hp'⟩ := P.p_bounds s
  rcases hp.eq_or_lt with h | h
  · have hz (x : S → Bool) : P.law x * (if x s then 1 else 0) = 0 := by
      have hn (x : S → Bool) : 0 ≤ P.law x * (if x s then 1 else 0) :=
        mul_nonneg (P.law_nonneg _) (by split_ifs <;> norm_num)
      exact le_antisymm ((single_le_sum (fun y _ => hn y) (mem_univ x)).trans
        ((P.marginal s).trans h.symm).le) (hn x)
    unfold avg
    simp_rw [hz]
    norm_num [← h]
  obtain ⟨M,hK,hd,hg,hr⟩ := P.conditional_mix s N hs h a b K γ o valid counts
  have hb := M.per_single hp hp' (by
    intro _
    rw [hd,hK]
    exact P.degree_estimate s N hs (meet h))
  have he (v : (S → Bool) → ℝ) :
      P.p s * (∑ x : S → Bool, P.law x * (if x s then 1 else 0) / P.p s * v x) = avg v := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [hg, hr, he (fun x => (o x).gain a b), he (fun x => (o x).requests)] at hb
  exact hb

end
end Tuza.Credits.RegularPlan

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Regular demand calculations (Section 12 of Tuza.tex)

We work in the scaled units of Lemma 12.1.  The finite binomial average
below is an alternative to integrating over a local priority.  The degree
bounds, the distribution of crossing events, and the existence of the LP
solutions are separate combinatorial or probabilistic inputs.
-/

namespace Tuza.Credits

/-- Probability that a given pattern of `n` independent fair bits occurs. -/
def halfPow (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

theorem halfPow_nonneg (n : ℕ) : 0 ≤ halfPow n := by
  unfold halfPow
  positivity

theorem halfPow_le_one (n : ℕ) : halfPow n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem halfPow_anti {m n : ℕ} (h : m ≤ n) : halfPow n ≤ halfPow m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem halfPow_succ (n : ℕ) : halfPow (n + 1) = halfPow n / 2 := by
  simp only [halfPow, pow_succ]
  ring

theorem halfPow_add (m n : ℕ) : halfPow (m + n) = halfPow m * halfPow n :=
  pow_add _ _ _

/-- Crossing and winning the local priority test at degree `i`. -/
def phi (i : ℕ) : ℚ := (1 - halfPow (i + 1)) / (i + 1 : ℚ)

/-- Conditional on exactly `d` crossing neighbors, a uniform rank among
`d + 1` contenders wins with probability `1 / (d + 1)`. Summing these terms
with binomial weights and including the local crossing yields the paper's φ. -/
theorem priority_average (i : ℕ) :
    halfPow (i + 1) * (∑ d ∈ Finset.range (i + 1),
      (i.choose d : ℚ) / (d + 1 : ℚ)) = phi i := by
  have hchoose (d : ℕ) :
      (i.choose d : ℚ) / (d + 1 : ℚ) * (i + 1) = (i + 1).choose (d + 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    exact_mod_cast (Nat.choose_mul_succ_eq i d).trans
      (Nat.choose_succ_right_eq (i + 1) d).symm
  have hsum := Nat.sum_range_choose (i + 1)
  rw [Finset.sum_range_succ', Nat.choose_zero_right] at hsum
  have hsum' : (∑ d ∈ Finset.range (i + 1), ((i + 1).choose (d + 1) : ℚ)) + 1 =
      2 ^ (i + 1) := by exact_mod_cast hsum
  have hpow : halfPow (i + 1) * 2 ^ (i + 1) = 1 := by
    rw [halfPow, ← mul_pow]
    norm_num
  rw [phi, eq_div_iff (by positivity), mul_assoc, Finset.sum_mul]
  simp_rw [hchoose]
  rw [eq_sub_iff_add_eq.mpr hsum']
  linarith

theorem phi_nonneg (i : ℕ) : 0 ≤ phi i :=
  div_nonneg (sub_nonneg.mpr (halfPow_le_one _)) (by positivity)

theorem phi_le_half (i : ℕ) : phi i ≤ 1 / 2 := by
  cases i with
  | zero => decide +kernel
  | succ i =>
    apply div_le_div₀ (by norm_num) (sub_le_self _ (halfPow_nonneg _)) (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) i]

/-- For large degree, the drop in φ is too small to offset even one unit. -/
theorem phi_drop {i : ℕ} (hi : 10 ≤ i) : phi i - phi (i + 1) ≤ 1 / 132 := by
  have hi' : (10 : ℚ) ≤ i := by exact_mod_cast hi
  have hu : phi i ≤ 1 / 11 :=
    div_le_div₀ (by norm_num) (sub_le_self _ (halfPow_nonneg _)) (by norm_num) (by linarith)
  have he (k : ℕ) : phi k * (k + 1 : ℚ) = 1 - halfPow (k + 1) :=
    div_mul_cancel₀ _ (by positivity)
  have he' := he (i + 1)
  push_cast at he'
  apply le_of_mul_le_mul_right _ (show 0 < (i : ℚ) + 1 + 1 from by positivity)
  linarith [he i, halfPow_anti (show i + 1 ≤ i + 1 + 1 from Nat.le_succ _)]

/-- The rounding condition for one choice in the primal program. -/
theorem threshold_cover {y w v θ : ℚ} (h : 1 ≤ y + w + v) :
    1 - 2 * θ ≤ y ∨ θ < w ∨ θ < v := by
  by_cases hy : 1 - 2 * θ ≤ y
  · exact .inl hy
  by_cases hw : θ < w
  · exact .inr (.inl hw)
  exact .inr (.inr (by linarith))

/-- The three demand rows E, N and M₀. -/
inductive Row where
  | exterior
  | plain
  | marked
  deriving DecidableEq

open Row

def Row.a : Row → ℚ
  | exterior => 1
  | plain | marked => 2

def Row.b (r : Row) (m : ℕ) : ℚ :=
  match r with
  | exterior => 1
  | plain => 2
  | marked => if m = 0 then 3 / 2 else 4 / 3

/-- The coefficient of φ in the demand credit. -/
def coeff (r : Row) (m j : ℕ) : ℚ :=
  halfPow m * (36 * halfPow j * r.a + 22 * r.b m)

/-- Demand credit with `m` two-branch requests and `j` heads-only requests. -/
def G (r : Row) (i m j : ℕ) : ℚ :=
  coeff r m j * phi i + 9 * m + 4 * j

private theorem a_bounds (r : Row) : 0 ≤ r.a ∧ r.a ≤ 2 := by
  cases r <;> decide

private theorem b_bounds (r : Row) (m : ℕ) : 0 ≤ r.b m ∧ r.b m ≤ 2 := by
  cases r <;> cases m <;> simp [Row.b] <;> norm_num

private theorem coeff_bounds (r : Row) (m j : ℕ) :
    0 ≤ coeff r m j ∧ coeff r m j ≤ halfPow m * 116 := by
  obtain ⟨ha, ha'⟩ := a_bounds r
  obtain ⟨hb, hb'⟩ := b_bounds r m
  have hp := halfPow_nonneg m
  have hq := halfPow_nonneg j
  unfold coeff
  constructor
  · positivity
  apply mul_le_mul_of_nonneg_left _ hp
  linarith [mul_le_mul_of_nonneg_right (halfPow_le_one j) ha]

private theorem degree_step (r : Row) {γ : ℚ} (hγ : 1 ≤ γ) {i : ℕ} (hi : 10 ≤ i) (m j : ℕ) :
    G r i m j + γ * i ≤ G r (i + 1) m j + γ * (i + 1 : ℕ) := by
  obtain ⟨hl, hu⟩ := coeff_bounds r m j
  unfold G
  push_cast
  linarith [halfPow_le_one m, mul_le_mul_of_nonneg_left (phi_drop hi) hl]

private theorem both_step (r : Row) (i : ℕ) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    G r i m j ≤ G r i (m + 1) j := by
  have hb : r.b (m + 1) = r.b m := by
    cases r <;> simp [Row.b, show m ≠ 0 by omega]
  have he : coeff r (m + 1) j = coeff r m j / 2 := by
    rw [coeff, coeff, hb, halfPow_succ]
    ring
  have hu : coeff r m j ≤ 29 := by
    have h2 : halfPow 2 = 1 / 4 := by decide +kernel
    linarith [(coeff_bounds r m j).2, halfPow_anti hm]
  unfold G
  rw [he]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (phi_nonneg i), phi_le_half i]

private theorem heads_step (r : Row) (i m : ℕ) {j : ℕ} (hj : 3 ≤ j) :
    G r i m j ≤ G r i m (j + 1) := by
  have hd : coeff r m j - coeff r m (j + 1) ≤ 9 / 2 := by
    have he : coeff r m j - coeff r m (j + 1) = halfPow m * (18 * halfPow j * r.a) := by
      rw [coeff, coeff, halfPow_succ]
      ring
    rw [he]
    obtain ⟨ha, ha'⟩ := a_bounds r
    have hp := halfPow_nonneg j
    have h3 : halfPow 3 = 1 / 8 := by decide +kernel
    apply le_trans (mul_le_of_le_one_left (by positivity) (halfPow_le_one _))
    linarith [mul_le_mul_of_nonneg_right (halfPow_anti hj) ha, congrArg (· * r.a) h3]
  unfold G
  push_cast
  linarith [mul_le_mul_of_nonneg_right hd (phi_nonneg i), phi_le_half i]

private theorem clamp (f : ℕ → ℚ) (k : ℕ) (h : ∀ n, k ≤ n → f n ≤ f (n + 1))
    (n : ℕ) : f (min n k) ≤ f n := by
  rcases le_total n k with hn | hn
  · rw [min_eq_left hn]
  rw [min_eq_right hn]
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (h n hn)

/-- The three columns of minima for zero, one, and at least two
two-branch requests. -/
def column (a b c : ℚ) (m : ℕ) : ℚ := if m = 0 then a else if m = 1 then b else c

private theorem table_bound (r : Row) (γ a b c : ℚ) (limit : ℕ) (hγ : 1 ≤ γ)
    (table : ∀ (i : Fin 11) (m : Fin 3) (j : Fin 4), i.val ≤ limit →
      column a b c m ≤ G r i m j + γ * i)
    (i m j : ℕ) (hi : min i 10 ≤ limit) :
    column a b c m ≤ G r i m j + γ * i := by
  have hc : column a b c m = column a b c (min m 2) := by
    unfold column
    split_ifs <;> first | rfl | omega
  rw [hc]
  calc
    _ ≤ G r (min i 10) (min m 2) (min j 3) + γ * (min i 10 : ℕ) :=
      table ⟨_, by omega⟩ ⟨_, by omega⟩ ⟨_, by omega⟩ hi
    _ ≤ G r i (min m 2) (min j 3) + γ * i :=
      clamp (fun n => G r n (min m 2) (min j 3) + γ * n) 10
        (fun _ hn => degree_step r hγ hn _ _) i
    _ ≤ G r i m (min j 3) + γ * i :=
      add_le_add_left (clamp (fun n => G r i n (min j 3)) 2
        (fun _ hn => both_step r i hn _) m) _
    _ ≤ G r i m j + γ * i :=
      add_le_add_left (clamp (G r i m) 3 (fun _ hn => heads_step r i m hn) j) _

theorem exterior_one (i m j : ℕ) :
    column (6371/448) (2979/160) (1163/48) m ≤ G exterior i m j + 1 * i :=
  table_bound _ _ _ _ _ 10 le_rfl (by decide +kernel) i m j (min_le_right _ _)

theorem plain_restricted (i m j : ℕ) (hi : i ≤ 2) :
    column (337/12) (80/3) (683/24) m ≤ G plain i m j + 1 * i :=
  table_bound _ _ _ _ _ 2 le_rfl (by decide +kernel) i m j ((min_le_left _ _).trans hi)

theorem exterior_two (i m j : ℕ) :
    column (1539/80) (515/24) (101/4) m ≤ G exterior i m j + 2 * i :=
  table_bound _ _ _ _ _ 10 (by norm_num) (by decide +kernel) i m j (min_le_right _ _)

theorem marked_two (i m j : ℕ) :
    column (3241/128) (955/36) (529/18) m ≤ G marked i m j + 2 * i :=
  table_bound _ _ _ _ _ 10 (by norm_num) (by decide +kernel) i m j (min_le_right _ _)

theorem plain_two (i m j : ℕ) :
    column (217/8) (2259/80) (731/24) m ≤ G plain i m j + 2 * i :=
  table_bound _ _ _ _ _ 10 (by norm_num) (by decide +kernel) i m j (min_le_right _ _)

/-- All five overall minima are attained at the specified integer triples. -/
theorem minimizing_triples :
    G exterior 6 0 0 + 6 = 6371/448 ∧
    G plain 2 1 1 + 2 = 80/3 ∧
    G exterior 4 0 0 + 2 * 4 = 1539/80 ∧
    G marked 5 0 1 + 2 * 5 = 3241/128 ∧
    G plain 5 0 1 + 2 * 5 = 217/8 := by
  decide +kernel

/-- Exactly the five permitted row pairs, with their degree parameter,
slope, and restriction on the degree of the second demand. -/
inductive Admissible : Row → Row → ℚ → ℚ → ℕ → Prop
  | typeOne {d : ℕ} (h : d ≤ 2) : Admissible exterior plain 10 1 d
  | typeTwo {d : ℕ} : Admissible exterior exterior 4 2 d
  | exteriorBase {d : ℕ} : Admissible exterior plain 8 2 d
  | markedBook {d : ℕ} : Admissible marked marked 10 2 d
  | noBook {d : ℕ} : Admissible plain plain 12 2 d

private theorem col_left {a b c : ℚ} (hb : a ≤ b) (hc : a ≤ c) (m : ℕ) :
    a ≤ column a b c m := by
  unfold column
  split_ifs <;> first | exact le_rfl | assumption

private theorem col_restricted (m : ℕ) : 80/3 ≤ column (337/12) (80/3) (683/24) m := by
  unfold column
  split_ifs <;> norm_num

/-- The paired demand bound in Lemma 12.1, before averaging. -/
theorem pair_bound {r s : Row} {K γ : ℚ} (i m j i' m' j' : ℕ)
    (h : Admissible r s K γ i') :
    30 + γ * (K - (i + i' : ℚ)) ≤ G r i m j + G s i' m' j' := by
  have hE (u v w : ℕ) : 1539/80 ≤ G exterior u v w + 2 * u :=
    (col_left (by norm_num) (by norm_num) v).trans (exterior_two u v w)
  have hN (u v w : ℕ) : 217/8 ≤ G plain u v w + 2 * u :=
    (col_left (by norm_num) (by norm_num) v).trans (plain_two u v w)
  have hM (u v w : ℕ) : 3241/128 ≤ G marked u v w + 2 * u :=
    (col_left (by norm_num) (by norm_num) v).trans (marked_two u v w)
  cases h with
  | typeOne hd =>
    have h₁ : 6371/448 ≤ G exterior i m j + 1 * i :=
      (col_left (by norm_num) (by norm_num) m).trans (exterior_one i m j)
    linarith [(col_restricted m').trans (plain_restricted i' m' j' hd)]
  | typeTwo => linarith [hE i m j, hE i' m' j']
  | exteriorBase => linarith [hE i m j, hN i' m' j']
  | markedBook => linarith [hM i m j, hM i' m' j']
  | noBook => linarith [hN i m j, hN i' m' j']

/-- The last averaging step in Lemma 12.1. Here `k` is the conditional
mean degree and `saving` is the conditional mean credit after transfers. -/
theorem enabled_budget {γ K p k saving : ℚ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2)
    (hk : k ≤ K + 2 * (1 - p)) (hs : 30 + γ * (K - k) ≤ saving) :
    30 ≤ 44 * (1 - p) + p * saving := by
  have hu : 30 - 2 * γ * (1 - p) ≤ saving := by
    linarith [mul_le_mul_of_nonneg_left hk hγ]
  have hgp : 0 ≤ 14 - 2 * γ * p := by
    linarith [mul_le_mul_of_nonneg_left hp' hγ]
  linarith [mul_le_mul_of_nonneg_left hu hp,
    mul_nonneg hgp (sub_nonneg.mpr hp')]

/-- Convert the two lower bounds for successful omissions into scaled credit,
including incoming transfers. -/
theorem branch_credit (r : Row) (i m j : ℕ) {heads tails : ℚ}
    (hh : halfPow (m + j) * (r.a / 2) * phi i ≤ heads)
    (ht : halfPow m * (r.b m / 2) * phi i ≤ tails) :
    G r i m j ≤ 72 * heads + 44 * tails + 9 * m + 4 * j := by
  rw [halfPow_add] at hh
  unfold G coeff
  linarith

end Tuza.Credits

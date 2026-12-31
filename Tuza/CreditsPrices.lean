import Tuza.CreditsTickets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local prices and bounded tests (§§14–21, 23)

These inequalities concern the payment formulas, including the cutoffs used
in the local-bills lemma. They do not prove the graph exclusions, the choice
of designations or that payments for different contacts can be combined.
-/

namespace Tuza.Credits
open Row

/-! ## Bounded tests and regular surplus -/

/-- When the local list is long, always protect the crossing, retaining
only the incoming transfers. -/
def localG (r : Row) (i m j : ℕ) : ℚ :=
  if 15 ≤ i + m + j then 9 * m + 4 * j else G r i m j

/-- Minimum from the regular-demand table, for the slopes used by that row. -/
def rowMinimum (r : Row) (γ : ℚ) : ℚ :=
  match r with
  | exterior => if γ = 1 then 6371/448 else 1539/80
  | plain => if γ = 1 then 80/3 else 217/8
  | marked => 3241/128

private theorem local_two (r : Row) (i m j : ℕ) :
    rowMinimum r 2 ≤ localG r i m j + 2 * i := by
  unfold localG
  split_ifs with h
  · have hn : (30 : ℚ) ≤ 9 * m + 4 * j + 2 * i := by
      exact_mod_cast (show 30 ≤ 9 * m + 4 * j + 2 * i by omega)
    apply le_trans _ hn
    cases r <;> decide +kernel
  cases r with
  | exterior =>
    have hn := exterior_two i m j
    norm_num [column, rowMinimum] at hn ⊢
    split_ifs at hn <;> linarith
  | plain =>
    have hn := plain_two i m j
    norm_num [column, rowMinimum] at hn ⊢
    split_ifs at hn <;> linarith
  | marked =>
    have hn := marked_two i m j
    norm_num [column, rowMinimum] at hn ⊢
    split_ifs at hn <;> linarith

private theorem local_exterior (i m j : ℕ) :
    rowMinimum exterior 1 ≤ localG exterior i m j + 1 * i := by
  have hn := exterior_one i m j
  have hs : (i : ℚ) + m + j ≤ 9 * m + 4 * j + i :=
    by exact_mod_cast (show i + m + j ≤ 9 * m + 4 * j + i by omega)
  norm_num [localG, rowMinimum, column] at hn ⊢
  split_ifs with h
  · have h' : (15 : ℚ) ≤ i + m + j := by exact_mod_cast h
    linarith
  split_ifs at hn <;> linarith

private theorem local_restricted (i m j : ℕ) (hi : i ≤ 2) :
    rowMinimum plain 1 ≤ localG plain i m j + 1 * i := by
  have hn := plain_restricted i m j hi
  norm_num [localG, rowMinimum, column] at hn ⊢
  split_ifs with h
  · have h' : (52 : ℚ) ≤ 9 * m + 4 * j + i :=
      by exact_mod_cast (show 52 ≤ 9 * m + 4 * j + i by omega)
    linarith
  split_ifs at hn <;> linarith

/-- Exact excesses in paper order, all at least 1/4. -/
theorem Admissible.margins {r s : Row} {K γ : ℚ} {d : ℕ} (h : Admissible r s K γ d) :
    let δ := rowMinimum r γ + rowMinimum s γ - (30 + γ * K)
    1/4 ≤ δ ∧ δ = (if γ = 1 then 1193/1344 else if K = 4 then 19/40
      else if K = 8 then 29/80 else if K = 10 then 41/64 else 1/4) := by
  cases h <;> decide +kernel

theorem local_pair_minima {r s : Row} {K γ : ℚ} (i m j i' m' j' : ℕ)
    (h : Admissible r s K γ i') :
    rowMinimum r γ + rowMinimum s γ ≤
      localG r i m j + localG s i' m' j' + γ * (i + i' : ℚ) := by
  cases h with
  | typeOne hd => linarith [local_exterior i m j, local_restricted i' m' j' hd]
  | typeTwo => linarith [local_two exterior i m j, local_two exterior i' m' j']
  | exteriorBase => linarith [local_two exterior i m j, local_two plain i' m' j']
  | markedBook => linarith [local_two marked i m j, local_two marked i' m' j']
  | noBook => linarith [local_two plain i m j, local_two plain i' m' j']

/-- Per-pair inequality retaining the extra quarter even after the cutoff. -/
theorem local_pair {r s : Row} {K γ : ℚ} (i m j i' m' j' : ℕ)
    (h : Admissible r s K γ i') :
    30 + 1/4 + γ * (K - (i + i' : ℚ)) ≤ localG r i m j + localG s i' m' j' := by
  linarith [h.margins.1, local_pair_minima i m j i' m' j' h]

/-- Averaging with the same conditional degree estimate keeps the quarter. -/
theorem enabled_surplus {γ K p k saving : ℚ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2)
    (hk : k ≤ K + 2 * (1 - p)) (hs : 30 + 1 / 4 + γ * (K - k) ≤ saving) :
    30 + 1/4 ≤ 44 * (1 - p) + p * saving := by
  have hu : 30 + 1/4 - 2 * γ * (1 - p) ≤ saving := by
    linarith [mul_le_mul_of_nonneg_left hk hγ]
  have hgp : 0 ≤ 14 - 1/4 - 2 * γ * p := by
    linarith [mul_le_mul_of_nonneg_left hp' hγ]
  linarith [mul_le_mul_of_nonneg_left hu hp,
    mul_nonneg hgp (sub_nonneg.mpr hp')]

/-- For a group of at least nine uses even the crossing price is affordable. -/
theorem large_ticket (g h l m b : ℕ) (hu : 9 ≤ g + h + l + m + b) :
    58 ≤ 14 + 14 * g + 27/2 * h + C l m b := by
  have h' : (9 : ℚ) ≤ g + h + l + m + b := by exact_mod_cast hu
  unfold C
  linarith [Nat.cast_nonneg (α := ℚ) g, Nat.cast_nonneg (α := ℚ) h,
    Nat.cast_nonneg (α := ℚ) l, Nat.cast_nonneg (α := ℚ) b]

/-- The common parity price can be used for three or more members.
For two, replacing the group by four fair tests still gives the stated budget. -/
theorem repeated_red (r k : ℕ) (hr : 2 ≤ r) (hk : k ≤ 2 * r) :
    (if 3 ≤ r then 58 else 58 * (1 - halfPow k)) ≤ 28 * (r : ℚ) := by
  split_ifs with h
  · have h' : (3 : ℚ) ≤ r := by exact_mod_cast h
    linarith
  · have hr' : r = 2 := by omega
    subst r
    have hk' := halfPow_anti (show k ≤ 4 by omega)
    rw [show halfPow 4 = 1/16 by decide +kernel] at hk'
    push_cast
    linarith

/-- The analogous cutoff for a common short label in class K. -/
theorem grouped_short (r : ℕ) (hr : 2 ≤ r) :
    (if 3 ≤ r then 58 else 58 * (1 - halfPow r)) ≤ (29 - 29/4 : ℚ) * r := by
  rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | h
  · decide +kernel
  rw [ite_eq_left h]
  have h' : (3 : ℚ) ≤ r := by exact_mod_cast h
  linarith

/-! ## Requests on a long demand -/

/-- Heads price net of incoming transfers. The factor `p` accounts for
any additional tests apart from the `j` requests. -/
def requestNet (p c : ℚ) (j : ℕ) : ℚ :=
  36 * (1 - p * halfPow j) - c * j

/-- The local-bills variant pays the crossing price for three or more requests. -/
def boundedNet (p c : ℚ) (j : ℕ) : ℚ :=
  if 3 ≤ j then 36 - c * j else requestNet p c j

theorem requestNet_le_bounded {p : ℚ} (hp : 0 ≤ p) (c : ℚ) (j : ℕ) :
    requestNet p c j ≤ boundedNet p c j := by
  unfold boundedNet requestNet
  split_ifs
  · linarith [mul_nonneg hp (halfPow_nonneg j)]
  exact le_rfl

private theorem request_cap (p c z : ℚ) (hc : 0 ≤ c)
    (small : ∀ j : Fin 3, requestNet p c j ≤ z) (large : 36 - c * 3 ≤ z) (j : ℕ) :
    boundedNet p c j ≤ z := by
  unfold boundedNet
  split_ifs with h
  · have h' : (3 : ℚ) ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left h' hc]
  exact small ⟨j, by omega⟩

/-- The class Y long price with two regular requests already included. -/
theorem fan_Y (j : ℕ) :
    87/2 + 22 + 2 * 5 + boundedNet 1 9 j ≤ 169/2 := by
  have h := request_cap 1 9 9 (by norm_num) (by decide +kernel) (by norm_num) j
  linarith

/-- The full-head 9.75 transfer calculation used in §§16, 17, 20. -/
theorem multiple_high (j : ℕ) : boundedNet 1 (39/4) j ≤ 33/4 :=
  request_cap _ _ _ (by norm_num) (by decide +kernel) (by norm_num) j

/-- The extra R duty leaves a factor 3/4. Even in the tight spoke case
the entire bill is within the weak single's budget. -/
theorem third_demand (j : ℕ) :
    22 + 15 + 29 + 116/16 + boundedNet (3/4) (39/4) j ≤ 86 := by
  have h := request_cap (3/4) (39/4) (51/4) (by norm_num) (by decide +kernel) (by norm_num) j
  linarith

/-- Class X, including the tails crossing payment. -/
theorem class_X (u j : ℕ) (hu : u ≤ 2) :
    22 + boundedNet (halfPow u) (39/4) j ≤
      (if u = 0 then 121/4 else if u = 1 then 40 else 49 : ℚ) := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
  · have h := request_cap (halfPow 0) (39/4) (33/4) (by norm_num)
      (by decide +kernel) (by norm_num) j
    norm_num
    linarith
  · have h := request_cap (halfPow 1) (39/4) 18 (by norm_num)
      (by decide +kernel) (by norm_num) j
    norm_num
    linarith
  · have h := request_cap (halfPow 2) (39/4) 27 (by norm_num)
      (by decide +kernel) (by norm_num) j
    norm_num
    linarith

/-- Three options, allowing all three enabled regular neighbors. -/
theorem priority_C_three (j : ℕ) :
    3 * (27/4) + 3 * 4 + boundedNet 1 (39/4) j ≤ 81/2 := by
  linarith [multiple_high j]

/-- Four or more options, with the lower rate for two or more requests. -/
theorem priority_C_many (j : ℕ) :
    36 + boundedNet 1 12 j ≤ 42 ∧
    (2 ≤ j → 36 + boundedNet 1 (43/4) j ≤ 83/2) := by
  constructor
  · have h := request_cap 1 12 6 (by norm_num) (by decide +kernel) (by norm_num) j
    linarith
  intro hj
  rcases (show j = 2 ∨ 3 ≤ j by omega) with rfl | h
  · decide +kernel
  rw [boundedNet, ite_eq_left h]
  have h' : (3 : ℚ) ≤ j := by exact_mod_cast h
  linarith

/-! ## Priority comparisons -/

/-- A uniform rank among d+1 contenders beats all d neighbors at least
as often as d separate fair permission tests would. -/
theorem priority_rank (d : ℕ) : halfPow d ≤ 1 / (d + 1 : ℚ) := by
  rw [le_div_iff₀ (by positivity)]
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    rw [halfPow_succ]
    push_cast
    linarith [halfPow_le_one d]

/-- Binomially averaging the rank inequality over active neighbors yields
the (3/4)^k lower bound used for shared priorities. -/
theorem priority_product (k : ℕ) : (3/4 : ℚ)^k ≤ 2 * phi k := by
  have hb : (3/4 : ℚ)^k =
      halfPow k * (∑ d ∈ Finset.range (k + 1), halfPow d * k.choose d) := by
    rw [show (3/4 : ℚ) = (1/2) * (1/2 + 1) by norm_num, mul_pow, add_pow]
    simp [halfPow]
  rw [hb, ← priority_average, halfPow_succ, ← mul_assoc,
    show 2 * (halfPow k / 2) = halfPow k by ring]
  apply mul_le_mul_of_nonneg_left _ (halfPow_nonneg _)
  refine Finset.sum_le_sum fun d _ => ?_
  have h := mul_le_mul_of_nonneg_right (priority_rank d) (Nat.cast_nonneg (α := ℚ) (k.choose d))
  rwa [div_mul_eq_mul_div, one_mul] at h

/-- Permission types for a designated short contact at class P. -/
inductive Permission where
  | paid
  | free
  | mutual
  | tails
  deriving DecidableEq

def Permission.prob : Permission → ℚ
  | .paid | .free => 1
  | .mutual => 1/2
  | .tails => 11/29

def Permission.fee (p : Permission) : ℚ := if p = .paid then 9 else 0

/-- Two tails permissions use the same branch coin. -/
def jointFloor (p q : Permission) : ℚ :=
  if p = .tails ∧ q = .tails then 11/29 else p.prob * q.prob

theorem pair_gain (p q : Permission) {joint : ℚ} (hj : jointFloor p q ≤ joint) :
    31/2 ≤ 29/2 * (p.prob + q.prob + joint) - p.fee - q.fee := by
  have h : 31/2 ≤ 29/2 * (p.prob + q.prob + jointFloor p q) - p.fee - q.fee := by
    cases p <;> cases q <;> decide +kernel
  linarith

/-- The 58-unit long payment and the reduced short-list bill at P. -/
theorem class_P (p q : Permission) {joint : ℚ} (hj : jointFloor p q ≤ joint) :
    58 + 87/2 - 29/2 * (p.prob + q.prob + joint) + p.fee + q.fee ≤ 86 := by
  linarith [pair_gain p q hj]

/-- The O and short M price check for a single designation. -/
theorem single_gain (p : Permission) : 11/2 ≤ 29/2 * p.prob - p.fee := by
  cases p <;> decide +kernel

/-- K with a possible marked addition. The two allowed cases here are
no obligation (at most six neighbors) and a shared red (at most four). -/
theorem class_K (n : ℕ) (shared : Bool) (hn : n ≤ if shared then 4 else 6) :
    1 + 11/3 ≤ (if shared then 27/2 else 18 : ℚ) - 4 * n / 2 := by
  cases shared <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢
  · have h : (n : ℚ) ≤ 6 := by exact_mod_cast hn
    linarith
  · have h : (n : ℚ) ≤ 4 := by exact_mod_cast hn
    linarith

/-- U₂ with `k` paid permissions and the remaining permissions split. -/
theorem class_U_two (k : ℕ) (hk : k ≤ 2) {success : ℚ}
    (hs : (3 / 4 : ℚ) ^ (2 - k) ≤ success) :
    22 + 77/4 + 18 + 10 + 36 * (1 - success) + 5 * k ≤ 85 := by
  have tab : ∀ x : Fin 3, (81/4 : ℚ) ≤ 36 * (3/4)^(2 - x.val) - 5 * x.val := by
    decide +kernel
  have h := tab ⟨k, by omega⟩
  dsimp at h
  linarith

/-- U, with no exterior base on the long demand. The four potential
charges other than the one-unit charge are slots or regular neighbors. -/
theorem class_U (i k n : ℕ) (hi : 1 ≤ i) (hk : k ≤ i) (hi' : i ≤ 3)
    (hn : n + i ≤ 4) {success : ℚ} (hs : (3 / 4 : ℚ) ^ (i - k) ≤ success) :
    17/2 ≤ 36 * success - 5 * (k + n : ℚ) - 1 := by
  have tab : ∀ x y : Fin 4, 1 ≤ x.val → y.val ≤ x.val →
      (17/2 : ℚ) ≤ 36 * (3/4) ^ (x.val - y.val) - 5 * (y.val + 4 - x.val : ℚ) - 1 := by
    decide +kernel
  have h := tab ⟨i, by omega⟩ ⟨k, by omega⟩ hi hk
  have hn' : (n : ℚ) + i ≤ 4 := by exact_mod_cast hn
  dsimp at h
  linarith

/-- U, with an exterior base and a paid or split slot. -/
theorem class_U_base (paid : Bool) :
    17/2 ≤ 36 * (if paid then 5/8 else 3/8 + (1/8)/2 : ℚ) -
      5 * (if paid then 2 else 1) - 1 := by
  cases paid <;> decide +kernel

/-- Two priority splits (§16). With independent tip tests and a shared
uniform priority, the expected heads cost equals 15. -/
theorem shared_splits : 36 * (1 - 2 * phi 2) = 15 := by
  decide +kernel

/-- With at least one independent random-subset permission the alternative
denial calculation still leaves enough of the 24.5 budget for the price 9. -/
theorem subset_split {p q : ℚ} (hp : p ≤ 11 / 48) (hq : q ≤ 1 / 4) :
    9 + 36 * (1 - (1 - p) * (1 - q)) ≤ 49/2 := by
  have h := mul_le_mul (sub_le_sub_left hp (1 : ℚ)) (sub_le_sub_left hq (1 : ℚ))
    (by norm_num) (by linarith)
  linarith

/-- Class B with `x` options at the long demand and `k` priority duties. -/
theorem priority_B (x k : ℕ) (hx : x ≤ 2) (hk : x + k ≤ 3)
    {success : ℚ} (hs : (3 / 4 : ℚ) ^ k ≤ success) :
    27/4 * (2 + x : ℚ) + 4 * (4 - x - k : ℚ) + 2 + 36 * (1 - success) ≤ 42 := by
  have tab : ∀ (a : Fin 3) (b : Fin 4), a.val + b.val ≤ 3 →
      27/4 * (2 + a.val : ℚ) + 4 * (4 - a.val - b.val : ℚ) + 2 +
        36 * (1 - (3/4 : ℚ)^b.val) ≤ 42 := by decide +kernel
  have h := tab ⟨x, by omega⟩ ⟨k, by omega⟩ hk
  dsimp at h
  linarith

/-- The class B inequality applied to the exact shared-priority average. -/
theorem priority_B_rank (x k : ℕ) (hx : x ≤ 2) (hk : x + k ≤ 3) :
    27/4 * (2 + x : ℚ) + 4 * (4 - x - k : ℚ) + 2 + 36 * (1 - 2 * phi k) ≤ 42 :=
  priority_B x k hx hk (priority_product k)

end Tuza.Credits

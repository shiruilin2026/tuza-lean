import Tuza.Credits

/-!
# Released-base ticket inequalities (Section 18 of Tuza.tex)

These estimates start from counts of the different uses of a released base.
They apply to the cost formulas in Section 18. They do not assert that the
graph realizes the stated conditioning, independence or savings events.
-/

namespace Tuza.Credits

/-- Lower bound on the probability of no requirement from `k` conditional uses. -/
def N (k : ℕ) : ℚ := halfPow (k / 2) * (3 / 4 : ℚ) ^ (k % 2)

theorem N_nonneg (k : ℕ) : 0 ≤ N k :=
  mul_nonneg (halfPow_nonneg _) (by positivity)

theorem N_le (k : ℕ) : N k ≤ halfPow (k / 2) :=
  mul_le_of_le_one_right (halfPow_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

theorem N_le_one (k : ℕ) : N k ≤ 1 := (N_le k).trans (halfPow_le_one _)

theorem N_step (k : ℕ) : N k - N (k + 1) = halfPow (k / 2) / 4 := by
  unfold N
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [hk, show (k + 1) / 2 = k / 2 by omega, show (k + 1) % 2 = 1 by omega]
    ring
  · rw [hk, show (k + 1) / 2 = k / 2 + 1 by omega, show (k + 1) % 2 = 0 by omega,
      halfPow_succ]
    ring

theorem N_union (k : ℕ) : 1 - N k ≤ k / 4 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    push_cast
    linarith [N_step k, halfPow_le_one (k / 2)]

/-- A group of identical tests on a fresh bit. -/
theorem shared_test (j : ℕ) : (3 / 4 : ℚ) ^ j ≤ (1 + halfPow j) / 2 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [halfPow_succ, pow_succ]
    linarith [halfPow_le_one j]

private theorem N_unpaired (k : ℕ) : N k ≤ (3 / 4 : ℚ) ^ k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [pow_succ]
    linarith [N_step k, N_le k]

private theorem group_product (groups : List ℕ) :
    (3 / 4 : ℚ) ^ groups.sum ≤ (groups.map fun j => (1 + halfPow j) / 2).prod := by
  induction groups with
  | nil => simp
  | cons j groups ih =>
    simp only [List.sum_cons, pow_add, List.map_cons, List.prod_cons]
    exact mul_le_mul (shared_test j) ih (by positivity)
      (le_trans (by positivity) (shared_test j))

/-- The product for `t` reciprocal pairs and arbitrary independent groups of
remaining conditional users always admits the same count-only lower bound. -/
theorem conditional_groups (t : ℕ) (groups : List ℕ) :
    N (2 * t + groups.sum) ≤
      halfPow t * (groups.map fun j => (1 + halfPow j) / 2).prod := by
  have hs (k : ℕ) : N (2 * t + k) = halfPow t * N k := by
    unfold N
    rw [show (2 * t + k) / 2 = t + k / 2 by omega,
      show (2 * t + k) % 2 = k % 2 by omega, halfPow_add, mul_assoc]
  rw [hs]
  exact mul_le_mul_of_nonneg_left ((N_unpaired _).trans (group_product groups)) (halfPow_nonneg t)

/-- Contributions from conditional users (both branches and heads only)
and from light users. -/
def C (l m b : ℕ) : ℚ := 15/2 * l + 5 * m + 27/4 * b

/-- Cost upper bound for the union of the requirements of these users. -/
def U (l m b : ℕ) : ℚ :=
  36 * (1 - halfPow b * N (l + m)) + 22 * (1 - N l)

theorem C_nonneg (l m b : ℕ) : 0 ≤ C l m b := by
  unfold C
  positivity

theorem U_nonneg (l m b : ℕ) : 0 ≤ U l m b := by
  have h := mul_le_of_le_one_right (halfPow_nonneg b) (N_le_one (l + m))
  unfold U
  linarith [N_le_one l, halfPow_le_one b]

theorem U_refined (l m b : ℕ) :
    U l m b ≤ 36 * (1 - halfPow b) + (11/2 + 9 * halfPow b) * l + 9 * halfPow b * m := by
  have h := N_union (l + m)
  push_cast at h
  unfold U
  linarith [N_union l, mul_le_mul_of_nonneg_left h (halfPow_nonneg b)]

private theorem halfPow_union (b : ℕ) : 1 - halfPow b ≤ b / 2 := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    rw [halfPow_succ]
    push_cast
    linarith [halfPow_le_one b]

theorem U_linear (l m b : ℕ) : U l m b ≤ 18 * b + 29/2 * l + 9 * m := by
  linarith [U_refined l m b, halfPow_union b,
    mul_le_mul_of_nonneg_right (halfPow_le_one b) (Nat.cast_nonneg (α := ℚ) l),
    mul_le_mul_of_nonneg_right (halfPow_le_one b) (Nat.cast_nonneg (α := ℚ) m)]

theorem U_le_four_C (l m b : ℕ) : U l m b ≤ 4 * C l m b := by
  unfold C
  linarith [U_linear l m b, Nat.cast_nonneg (α := ℚ) l, Nat.cast_nonneg (α := ℚ) m,
    Nat.cast_nonneg (α := ℚ) b]

/-- Excess over the contributions before spending the ticket. -/
def excess (l m b : ℕ) : ℚ := U l m b - C l m b

private theorem halfPow_half {n : ℕ} (hn : 2 ≤ n) : halfPow (n / 2) ≤ 1/2 :=
  (halfPow_anti (show 1 ≤ n / 2 by omega)).trans (by decide +kernel)

private theorem half_step (n b : ℕ) (hn : 2 ≤ n) :
    halfPow b * (N n - N (n + 1)) ≤ 1/8 := by
  rw [N_step]
  have h : 0 ≤ halfPow (n / 2) / 4 := div_nonneg (halfPow_nonneg _) (by norm_num)
  apply le_trans (mul_le_of_le_one_left h (halfPow_le_one b))
  linarith [halfPow_half hn]

private theorem excess_l {l : ℕ} (hl : 2 ≤ l) (m b : ℕ) :
    excess (l + 1) m b ≤ excess l m b := by
  unfold excess U C
  rw [show l + 1 + m = l + m + 1 by omega]
  push_cast
  linarith [half_step (l + m) b (by omega), N_step l, halfPow_half hl]

private theorem excess_m (l : ℕ) {m : ℕ} (hm : 2 ≤ m) (b : ℕ) :
    excess l (m + 1) b ≤ excess l m b := by
  unfold excess U C
  rw [← Nat.add_assoc]
  push_cast
  linarith [half_step (l + m) b (by omega)]

private theorem excess_b (l m : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    excess l m (b + 1) ≤ excess l m b := by
  have hq : halfPow b ≤ 1 / 4 := (halfPow_anti hb).trans (by decide +kernel)
  unfold excess U C
  rw [halfPow_succ]
  push_cast
  linarith [mul_le_of_le_one_right (halfPow_nonneg b) (N_le_one (l + m))]

private theorem cap (f : ℕ → ℚ) (k : ℕ) (h : ∀ n, k ≤ n → f (n + 1) ≤ f n) (n : ℕ) :
    f n ≤ f (min n k) := by
  rcases le_total n k with hn | hn
  · rw [min_eq_left hn]
  rw [min_eq_right hn]
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (h n hn).trans ih

/-- With fewer than three of each of the other uses, the indicated number
of heads-only conditional users maximizes the excess. -/
theorem optimal_heads {l b : ℕ} (hl : l ≤ 2) (hb : b ≤ 2) (m : ℕ) :
    excess l m b ≤ excess l (if b = 0 then 2 - l else 0) b := by
  have tab : ∀ x y z : Fin 3,
      excess x y z ≤ excess x (if z.val = 0 then 2 - x.val else 0) z := by
    decide +kernel
  exact (cap (fun n => excess l n b) 2 (fun _ hn => excess_m l hn b) m).trans
    (tab ⟨l, by omega⟩ ⟨min m 2, by omega⟩ ⟨b, by omega⟩)

/-- The sole exceptional triple. Capping `l` at three instead of two
keeps all triples strictly above the exception out of its preimage. -/
theorem basic_ticket (l m b : ℕ) (hne : l ≠ 2 ∨ m ≠ 0 ∨ b ≠ 1) :
    U l m b ≤ C l m b + 14 := by
  have tab : ∀ (x : Fin 4) (y z : Fin 3), (x.val ≠ 2 ∨ y.val ≠ 0 ∨ z.val ≠ 1) →
      excess x y z ≤ 14 := by decide +kernel
  have h : excess l m b ≤ 14 := by
    calc
      _ ≤ excess (min l 3) m b :=
        cap (fun n => excess n m b) 3 (fun _ hn => excess_l (by omega) m b) l
      _ ≤ excess (min l 3) (min m 2) b :=
        cap (fun n => excess (min l 3) n b) 2 (fun _ hn => excess_m _ hn b) m
      _ ≤ excess (min l 3) (min m 2) (min b 2) :=
        cap (excess (min l 3) (min m 2)) 2 (fun _ hn => excess_b _ _ hn) b
      _ ≤ 14 := tab ⟨min l 3, by omega⟩ ⟨min m 2, by omega⟩ ⟨min b 2, by omega⟩ (by
        dsimp
        omega)
  unfold excess at h
  linarith

/-- The exact exceptional deficit and the two ways it is covered.
The second estimate uses the independent-test lower bound. The last
deducts the smaller of the two stated simultaneous-purchase savings. -/
theorem exceptional_ticket :
    excess 2 0 1 = 14 + 9/4 ∧
    36 * (1 - halfPow 1 * (3/4)^2) + 22 * (1 - (3/4)^2) ≤ C 2 0 1 + 14 ∧
    U 2 0 1 - 72 * halfPow 5 ≤ C 2 0 1 + 14 := by
  decide +kernel

/-- Excess for one class G user before applying its exception. -/
def Q (l m b : ℕ) : ℚ := 1 + U l m b / 2 - C l m b

/-- The four cases of equation (ticket-Q). -/
theorem ticket_Q (l m b : ℕ) :
    Q l m b ≤ if b = 0 then (1 : ℚ) - l/4 - m/2
      else if b = 1 then (13 : ℚ)/4 - 5/2 * l - 11/4 * m
      else if b = 2 then (1 : ℚ) - 29/8 * l - 31/8 * m
      else -5/4 := by
  have hu := U_refined l m b
  have hl := Nat.cast_nonneg (α := ℚ) l
  have hm := Nat.cast_nonneg (α := ℚ) m
  unfold Q C
  split_ifs with h0 h1 h2
  · subst b
    norm_num [halfPow] at hu ⊢
    linarith
  · subst b
    norm_num [halfPow] at hu ⊢
    linarith
  · subst b
    norm_num [halfPow] at hu ⊢
    linarith
  · have hb : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
    linarith [halfPow_nonneg b, mul_le_mul_of_nonneg_right (halfPow_le_one b) hl,
      mul_le_mul_of_nonneg_right (halfPow_le_one b) hm]

private theorem positive_Q {l m b : ℕ} (hq : 0 < Q l m b) : l + m + b < 4 := by
  have h := ticket_Q l m b
  have hl := Nat.cast_nonneg (α := ℚ) l
  have hm := Nat.cast_nonneg (α := ℚ) m
  suffices (l : ℚ) + m + b < 4 by exact_mod_cast this
  split_ifs at h with h0 h1 h2
  · subst b
    push_cast
    linarith
  · subst b
    push_cast
    linarith
  · subst b
    push_cast
    linarith
  · linarith

theorem Q_mixed (l m b : ℕ) : Q l m b ≤ 29/4 * halfPow (l + m + b) := by
  by_cases hq : 0 < Q l m b
  · have h := positive_Q hq
    have tab : ∀ x y z : Fin 4, Q x y z ≤ 29/4 * halfPow (x.val + y.val + z.val) := by
      decide +kernel
    exact tab ⟨l, by omega⟩ ⟨m, by omega⟩ ⟨b, by omega⟩
  · exact le_trans (le_of_not_gt hq) (mul_nonneg (by norm_num) (halfPow_nonneg _))

/-- The collective cost bound before G exceptions, where `r` counts all D′
and G users at this base. -/
def collective (r l m b : ℕ) : ℚ :=
  58 * (1 - halfPow r) + halfPow r * U l m b

theorem collective_expansion (g h l m b : ℕ) :
    collective (g + h) l m b =
      36 * (1 - halfPow (g + h + b) * N (l + m)) +
      22 * (1 - halfPow (g + h) * N l) := by
  unfold collective U
  rw [halfPow_add (g + h)]
  ring

private theorem collective_tail (r l m b : ℕ) (hr : 2 ≤ r) :
    halfPow r * U l m b ≤ C l m b := by
  have hu : halfPow r ≤ 1/4 := (halfPow_anti hr).trans (by decide +kernel)
  linarith [mul_le_mul_of_nonneg_right hu (U_nonneg l m b), U_le_four_C l m b]

/-- Three or more collective users leave a strictly positive margin. -/
theorem collective_many (r l m b : ℕ) (hr : 3 ≤ r) :
    collective r l m b < 14 + 27/2 * r + C l m b := by
  have ht := collective_tail r l m b (by omega)
  unfold collective
  rcases hr.eq_or_lt with he | hg
  · subst r
    norm_num [halfPow] at ht ⊢
    linarith
  · have h4 : (4 : ℚ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
    linarith [halfPow_nonneg r]

/-- Two D′ users with at least one unpaired request. -/
theorem collective_two (l m b : ℕ) :
    collective 2 l m b ≤ 14 + 27/2 + 16 + C l m b := by
  have ht := collective_tail 2 l m b (by decide)
  unfold collective
  norm_num [halfPow] at ht ⊢
  linarith

/-- Request allowance for a single unpaired D′ user. -/
def singleAllowance (l m b : ℕ) : ℚ :=
  if l = 0 ∧ m = 0 ∧ b = 1 then 43/4 else 12

/-- One unpaired D′ user, including the reduced request allowance. -/
theorem collective_one (l m b : ℕ) :
    collective 1 l m b + singleAllowance l m b ≤ 14 + 28 + C l m b := by
  have h : Q l m b + singleAllowance l m b ≤ 14 := by
    by_cases hq : 0 < Q l m b
    · have hp := positive_Q hq
      have tab : ∀ x y z : Fin 4, Q x y z + singleAllowance x y z ≤ 14 := by
        decide +kernel
      exact tab ⟨l, by omega⟩ ⟨m, by omega⟩ ⟨b, by omega⟩
    · unfold singleAllowance
      split_ifs <;> linarith
  unfold collective
  unfold Q at h
  rw [show halfPow 1 = 1 / 2 by decide +kernel]
  linarith

/-- Scaled per-user costs for two collective users, a mixed pair,
and a pair of individual users. -/
theorem paired_prices :
    (116 : ℚ) / 4 = 29/2 + 29/2 ∧
    (116 : ℚ) * (1/4 + 1/8) - 29/2 = 29 ∧
    (29 : ℚ) + (116 / 16) / 2 = 261/8 := by
  norm_num

private theorem cost_gap (l m b : ℕ) (hn : l + m + b ≠ 0) : 5 ≤ C l m b := by
  have h : (1 : ℚ) ≤ l + m + b := by
    exact_mod_cast (show 1 ≤ l + m + b by omega)
  unfold C
  linarith [Nat.cast_nonneg (α := ℚ) l, Nat.cast_nonneg (α := ℚ) b]

/-- The individual payment inequality after the quarter saving, for one
or two paired D′ users. -/
theorem individual_ticket (h l m b : ℕ) (h₁ : 1 ≤ h) (h₂ : h ≤ 2) :
    ((1 : ℚ) - h/4) * U l m b + 261/8 * h ≤ C l m b + 14 + 28 * h := by
  by_cases hz : l + m + b = 0
  · obtain ⟨rfl, rfl, rfl⟩ : l = 0 ∧ m = 0 ∧ b = 0 := by omega
    rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl <;> decide +kernel
  by_cases hn : l ≠ 2 ∨ m ≠ 0 ∨ b ≠ 1
  · have hc := cost_gap l m b hz
    have hu := basic_ticket l m b hn
    rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl <;> push_cast <;> linarith
  · obtain ⟨rfl, rfl, rfl⟩ : l = 2 ∧ m = 0 ∧ b = 1 := by omega
    rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl <;> decide +kernel

private theorem mixed_two (l m b : ℕ) :
    collective 2 l m b ≤ 83/2 + C l m b + 29/4 * halfPow (2 + l + m + b - 1) := by
  by_cases hz : l + m + b = 0
  · obtain ⟨rfl, rfl, rfl⟩ : l = 0 ∧ m = 0 ∧ b = 0 := by omega
    decide +kernel
  have h : (1 : ℚ) ≤ l + m + b := by
    exact_mod_cast (show 1 ≤ l + m + b by omega)
  unfold collective C
  rw [show halfPow 2 = 1/4 by decide +kernel]
  linarith [U_linear l m b, Nat.cast_nonneg (α := ℚ) l, Nat.cast_nonneg (α := ℚ) m,
    halfPow_nonneg (2 + l + m + b - 1)]

/-- For every mix with a class G user, the excess is at most the
saving from a pattern of three specified bits and one additional bit
for every other use. -/
theorem mixed_ticket (g h l m b : ℕ) (hg : 1 ≤ g) :
    collective (g + h) l m b - (14 + 14 * g + 27/2 * h + C l m b) ≤
      29/4 * halfPow (g + h + l + m + b - 1) := by
  rcases (show g + h = 1 ∨ g + h = 2 ∨ 3 ≤ g + h by omega) with h1 | h2 | h3
  · obtain ⟨rfl, rfl⟩ : g = 1 ∧ h = 0 := by omega
    rw [show 1 + 0 + l + m + b - 1 = l + m + b by omega]
    have hq := Q_mixed l m b
    unfold Q at hq
    unfold collective
    rw [show halfPow (1 + 0) = 1/2 by decide +kernel]
    push_cast
    linarith
  · rw [h2]
    have ht : (g : ℚ) + h = 2 := by exact_mod_cast h2
    have hg' : (1 : ℚ) ≤ g := by exact_mod_cast hg
    linarith [mixed_two l m b]
  · have hm := collective_many _ l m b h3
    push_cast at hm
    linarith [Nat.cast_nonneg (α := ℚ) g, halfPow_nonneg (g + h + l + m + b - 1)]

/-- The expanded cost inequality at a base with a G requirement, including
the discount for the event where the designated G user's red pays instead. -/
theorem mixed_after_saving (g h l m b : ℕ) (hg : 1 ≤ g) :
    36 * (1 - halfPow (g + h + b) * N (l + m)) +
      22 * (1 - halfPow (g + h) * N l) -
      58 * halfPow (3 + (g + h + l + m + b - 1)) ≤
      14 + 14 * g + 27/2 * h + C l m b := by
  rw [← collective_expansion, halfPow_add 3, show halfPow 3 = 1/8 by decide +kernel]
  linarith [mixed_ticket g h l m b hg]

end Tuza.Credits

import Tuza.TicketBits

/-! # Sampling the individual permissions (§§13, 19, 21)

The branch is common to all contacts. On heads, use a separate uniform
coordinate for each incidence. One successful value costs a quarter unit
on a contact of activation probability 1/4. -/
namespace Tuza.Requests
open Finset Tickets
open Credits (bit)
open scoped BigOperators
noncomputable section

theorem prod_mean {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a, b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ← sum_mul]
  ring

theorem below {n k : ℕ} (h : k ≤ n) :
    (𝔼 t : Fin n, bit (t.val < k)) = (k : ℚ) / n := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hc : #{t : Fin n | t.val < k} = k := by
    rcases h.eq_or_lt with rfl|hl
    · simp
    rw [show ({t : Fin n | t.val < k} : Finset (Fin n)) = Iio (⟨k, hl⟩ : Fin n) by
      ext t
      simp [Fin.lt_def], Fin.card_Iio]
  have he (t : Fin n) : bit (t.val < k) = if t.val < k then 1 else 0 := by
    split <;> simp_all
  simp only [he, sum_boole, hc]

/-- The exact weights in the scaled ledger, realized by one shared coin. -/
def heads (t : Fin 116) := decide (t.val < 72)

theorem branches (f : Bool → ℚ) :
    116 * (𝔼 t, f (heads t)) = 72 * f true + 44 * f false := by
  have he (t : Fin 116) : f (heads t) =
      bit (t.val < 72) * (f true - f false) + f false := by
    by_cases ht : t.val < 72 <;> simp [heads, ht]
  simp_rw [he]
  rw [expect_add_distrib, ← expect_mul, below (by decide), Fintype.expect_const]
  norm_num
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Draw (I : Type*) := I → Fin 72

/-- Factor a test against any observation not using its coordinate.
For example this permits conditioning on all tests at other incidences. -/
theorem fresh_test (i : I) (f : Fin 72 → ℚ) (g : Draw I → ℚ)
    (hg : ∀ s t, (∀ j, j ≠ i → s j = t j) → g s = g t) :
    (𝔼 s, f (s i) * g s) = (𝔼 t, f t) * (𝔼 s, g s) := by
  let e := Equiv.piSplitAt i (fun _ => Fin 72)
  let r (s : Draw I) : {j // j ≠ i} → Fin 72 := fun j => s j.val
  let h (v : {j // j ≠ i} → Fin 72) := g (e.symm (0, v))
  have ge (s : Draw I) : g s = h (r s) := by
    apply hg
    intro j hj
    simp [r, e, Equiv.piSplitAt_symm_apply, hj]
  have split (p : Fin 72 → ℚ) :
      (𝔼 s, p (s i) * g s) = (𝔼 t, p t) * (𝔼 v, h v) := by
    calc
      _ = 𝔼 z : Fin 72 × ({j // j ≠ i} → Fin 72), p z.1 * h z.2 := by
        apply Fintype.expect_equiv e
        intro s
        rw [ge]
        rfl
      _ = _ := by simp_rw [prod_mean, ← mul_expect, ← expect_mul]
  have base := split (fun _ => 1)
  simp only [one_mul, Fintype.expect_const] at base
  rw [split, base]

theorem draw_mean (i : I) (f : Fin 72 → ℚ) :
    (𝔼 s : Draw I, f (s i)) = 𝔼 t, f t := by
  simpa using fresh_test i f (fun _ => 1) (fun _ _ _ => rfl)

/-- Independence from cut, enabling decisions, priorities and page choices.
Their joint randomness can be any finite experiment Ω. -/
theorem independent {Ω : Type*} [Fintype Ω] (i : I) (f : Fin 72 → ℚ) (g : Ω → ℚ) :
    (𝔼 z : Draw I × Ω, f (z.1 i) * g z.2) = (𝔼 t, f t) * (𝔼 w, g w) := by
  rw [prod_mean]
  simp_rw [← mul_expect, ← expect_mul, draw_mean]

structure Policy where
  k : ℕ
  valid : k ≤ 72
  onTails : Bool

namespace Policy
def portion (n : ℕ) (h : n ≤ 72 := by decide) : Policy := ⟨n, h, false⟩
def tails : Policy := ⟨0, by decide, true⟩
def never : Policy := portion 0
def fullHead : Policy := portion 72

def granted (P : Policy) (b : Bool) (t : Fin 72) :=
  if b then t.val < P.k else P.onTails = true

def weight (P : Policy) : ℚ := P.k + 44 * bit (P.onTails = true)

theorem head_mean (P : Policy) (i : I) :
    (𝔼 s : Draw I, bit (P.granted true (s i))) = (P.k : ℚ) / 72 := by
  rw [draw_mean i (fun t => bit (P.granted true t))]
  exact below P.valid

theorem scaled (P : Policy) (i : I) :
    116 * (𝔼 t, 𝔼 s : Draw I, bit (P.granted (heads t) (s i))) = P.weight := by
  rw [branches (fun b => 𝔼 s : Draw I, bit (P.granted b (s i))), head_mean]
  change 72 * ((P.k : ℚ) / 72) +
    44 * (𝔼 _s : Draw I, bit (P.onTails = true)) = _
  rw [Fintype.expect_const, weight]
  ring

theorem grant_cost {Ω : Type*} [Fintype Ω] (P : Policy) (i : I) (A : Ω → Prop) :
    116 * (𝔼 t, 𝔼 s : Draw I, 𝔼 w, bit (P.granted (heads t) (s i) ∧ A w)) =
      P.weight * 𝔼 w, bit (A w) := by
  have he (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
    by_cases h : p <;> simp [h]
  simp_rw [he, ← mul_expect, ← expect_mul]
  rw [← mul_assoc, scaled]

/-- Any specified contacts in a family receive their independent permissions
on heads with the product probability. -/
theorem all_head (P : I → Policy) (S : Finset I) :
    (𝔼 s : Draw I, bit (∀ i ∈ S, (P i).granted true (s i))) =
      ∏ i ∈ S, ((P i).k : ℚ) / 72 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let g (s : Draw I) := bit (∀ j ∈ S, (P j).granted true (s j))
    have hg : ∀ s t, (∀ j, j ≠ i → s j = t j) → g s = g t := by
      intro s t h
      exact congrArg bit (propext (forall_congr' fun j => forall_congr' fun hj =>
        by rw [h j (ne_of_mem_of_not_mem hj hi)]))
    have he (s : Draw I) : bit (∀ j ∈ insert i S, (P j).granted true (s j)) =
        bit ((P i).granted true (s i)) * g s := by
      by_cases h : (P i).granted true (s i) <;> simp [g, h]
    simp_rw [he]
    rw [fresh_test i (fun t => bit ((P i).granted true t)) g hg, prod_insert hi,
      show (𝔼 t, bit ((P i).granted true t)) = ((P i).k : ℚ) / 72 from below (P i).valid]
    rw [show (𝔼 s, g s) = _ from ih]

theorem long_M (i : I) :
    (𝔼 t, 𝔼 s : Draw I, bit ((portion 44).granted (heads t) (s i))) = 11 / 29 := by
  have h := (portion 44).scaled i
  norm_num [weight, portion] at h ⊢
  linarith

theorem half_M (i : I) :
    (𝔼 s : Draw I, bit ((portion 36).granted true (s i))) = 1 / 2 := by
  rw [head_mean]
  norm_num [portion]

end Policy
end
end Tuza.Requests

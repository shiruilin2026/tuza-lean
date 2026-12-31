import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign test (Lemma 23.2)

Use the uniform average on the Boolean cube. The Walsh expansion can be
processed recursively, by taking the half-sum and half-difference of the
two slices. This gives the coefficient divisibility and fourth moment
bounds with the same recursion and avoids choosing an ordering of monomials.
-/

namespace Tuza.Signs

open Finset
open scoped BigOperators
noncomputable section

/-- A string of independent fair signs under uniform averaging. The value
`true` represents +1 and `false` represents -1. -/
abbrev Cube (m : ℕ) := Fin m → Bool

/-- A finite sum of integer terms, each supported on at most `d` coordinates. -/
def LocalSum {m : ℕ} (d : ℕ) (f : Cube m → ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Finset (Fin m)) (g : Fin n → Cube m → ℤ),
    (∀ i, (s i).card ≤ d) ∧
    (∀ i x y, (∀ j ∈ s i, x j = y j) → g i x = g i y) ∧
    ∀ x, f x = ∑ i, (g i x : ℝ)

variable {m d : ℕ}

/-- Slice of the expansion without the first sign. -/
def evenPart (f : Cube (m+1) → ℝ) (x : Cube m) : ℝ :=
  (f (Fin.cons true x) + f (Fin.cons false x)) / 2

/-- Coefficient of the first sign, as a function of the other signs. -/
def oddPart (f : Cube (m+1) → ℝ) (x : Cube m) : ℝ :=
  (f (Fin.cons true x) - f (Fin.cons false x)) / 2

/-- Recursive description of degree at most `d` and coefficients satisfying
`P`. Each odd branch consumes one unit of degree. -/
def Walsh (P : ℝ → Prop) : {n : ℕ} → ℕ → (Cube n → ℝ) → Prop
  | 0, _, f => P (f fun _ => true)
  | _ + 1, k, f =>
    Walsh P k (evenPart f) ∧ Walsh P (k - 1) (oddPart f) ∧ (k = 0 → oddPart f = 0)

/-- An integer coefficient in the rescaled expansion. -/
def Integral (x : ℝ) : Prop := ∃ z : ℤ, x = z

lemma walsh_zero (m d : ℕ) : Walsh Integral d (0 : Cube m → ℝ) := by
  induction m generalizing d with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    have hu : evenPart (0 : Cube (m+1) → ℝ) = 0 := by ext; simp [evenPart]
    have hv : oddPart (0 : Cube (m+1) → ℝ) = 0 := by ext; simp [oddPart]
    rw [Walsh, hu, hv]
    exact ⟨ih d, ih _, fun _ => rfl⟩

lemma walsh_add {f g : Cube m → ℝ} (hf : Walsh Integral d f) (hg : Walsh Integral d g) :
    Walsh Integral d (f + g) := by
  induction m generalizing d with
  | zero =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by simp [ha, hb]⟩
  | succ m ih =>
    rw [Walsh] at hf hg ⊢
    have hu : evenPart (f + g) = evenPart f + evenPart g := by
      ext; simp [evenPart]; ring
    have hv : oddPart (f + g) = oddPart f + oddPart g := by
      ext; simp [oddPart]; ring
    rw [hu, hv]
    exact ⟨ih hf.1 hg.1, ih hf.2.1 hg.2.1, fun h => by rw [hf.2.2 h, hg.2.2 h, add_zero]⟩

/-- Removing one coordinate from the support loses at most one factor of
two from the scaling. The odd branch also loses a unit of degree. -/
lemma walsh_local {e : ℕ} (s : Finset (Fin m)) (g : Cube m → ℤ)
    (hd : s.card ≤ d) (he : s.card ≤ e)
    (hg : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y) :
    Walsh Integral d (fun x => (2 : ℝ)^e * g x) := by
  induction m generalizing d e with
  | zero =>
    exact ⟨2^e * g (fun _ => true), by simp⟩
  | succ m ih =>
    let t := univ.filter fun i : Fin m => i.succ ∈ s
    have ht : t.card ≤ (s.erase 0).card := by
      apply card_le_card_of_injOn Fin.succ _ (Fin.succ_injective m).injOn
      intro i hi
      exact mem_erase.mpr ⟨Fin.succ_ne_zero i, (mem_filter.mp hi).2⟩
    let G (b : Bool) (x : Cube m) := g (Fin.cons b x)
    have hG (b : Bool) (x y : Cube m) (h : ∀ j ∈ t, x j = y j) : G b x = G b y := by
      apply hg
      intro i hi
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa using h j (mem_filter.mpr ⟨mem_univ _, hi⟩)
    let f (x : Cube (m+1)) := (2 : ℝ)^e * g x
    change Walsh Integral d f
    rw [Walsh]
    by_cases hs : 0 ∈ s
    · rw [card_erase_of_mem hs] at ht
      have hpos := card_pos.mpr (show s.Nonempty from ⟨0, hs⟩)
      have hpow : (2 : ℝ)^e = 2^(e-1) * (2 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hu : evenPart f = fun x => (2 : ℝ)^(e-1) * ((G true x + G false x : ℤ) : ℝ) := by
        ext x
        simp only [evenPart, f, G, hpow, Int.cast_add]
        ring
      have hv : oddPart f = fun x => (2 : ℝ)^(e-1) * ((G true x - G false x : ℤ) : ℝ) := by
        ext x
        simp only [oddPart, f, G, hpow, Int.cast_sub]
        ring
      rw [hu, hv]
      refine ⟨ih t (fun x => G true x + G false x) (by omega) (by omega) ?_,
        ih t (fun x => G true x - G false x) (by omega) (by omega) ?_, by omega⟩
      · intro x y h
        rw [hG true x y h, hG false x y h]
      · intro x y h
        rw [hG true x y h, hG false x y h]
    · rw [erase_eq_of_notMem hs] at ht
      have hsame (x : Cube m) : g (Fin.cons false x) = g (Fin.cons true x) := by
        apply hg
        intro i hi
        cases i using Fin.cases with
        | zero => exact (hs hi).elim
        | succ j => simp
      have hu : evenPart f = fun x => (2 : ℝ)^e * G true x := by
        ext x
        simp only [evenPart, f, G, hsame]
        ring
      have hv : oddPart f = 0 := by
        ext x
        simp [oddPart, f, hsame]
      rw [hu, hv]
      exact ⟨ih t (G true) (ht.trans hd) (ht.trans he) (hG true), walsh_zero _ _, fun _ => rfl⟩

/-- The coefficients of `2^d f` are integers, and its degree is at most `d`. -/
lemma LocalSum.walsh {f : Cube m → ℝ} (h : LocalSum d f) :
    Walsh Integral d (fun x => (2 : ℝ)^d * f x) := by
  obtain ⟨n, s, g, hd, hg, hf⟩ := h
  have hsum : (fun x => (2 : ℝ)^d * f x) = ∑ i, fun x => (2 : ℝ)^d * g i x := by
    ext x
    simp [hf, mul_sum, sum_apply]
  rw [hsum]
  exact sum_induction _ (Walsh Integral d) (fun _ _ => walsh_add) (walsh_zero _ _)
    fun i _ => walsh_local (s i) (g i) (hd i) (hd i) (hg i)

lemma expect_empty (f : Cube 0 → ℝ) : (𝔼 x, f x) = f (fun _ => true) := by
  calc
    _ = 𝔼 _ : Cube 0, f (fun _ => true) :=
      expect_congr rfl (fun x _ => congrArg f (Subsingleton.elim _ _))
    _ = _ := Fintype.expect_const _

/-- Average over the first sign. -/
lemma expect_succ (f : Cube (m+1) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Cube m, (f (Fin.cons true x) + f (Fin.cons false x)) / 2 := by
  calc
    _ = 𝔼 p : Bool × Cube m, f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (m+1) => Bool) _ _
        (fun _ => rfl)).symm
    _ = 𝔼 x : Cube m, 𝔼 b : Bool, f (Fin.cons b x) := by
      rw [← univ_product_univ, expect_product, expect_comm]
    _ = _ := by
      apply expect_congr rfl
      intro x _
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
      norm_num

lemma expect_sq (f : Cube (m+1) → ℝ) :
    (𝔼 x, f x ^ 2) = (𝔼 x, evenPart f x ^ 2) + (𝔼 x, oddPart f x ^ 2) := by
  rw [expect_succ, ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  unfold evenPart oddPart
  ring

lemma expect_fourth (f : Cube (m+1) → ℝ) :
    (𝔼 x, f x ^ 4) = (𝔼 x, evenPart f x ^ 4) +
      6 * (𝔼 x, evenPart f x ^ 2 * oddPart f x ^ 2) + (𝔼 x, oddPart f x ^ 4) := by
  rw [expect_succ, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  unfold evenPart oddPart
  ring

/-- The all-true vertex sums all the coefficients. On the integer lattice
each coefficient is bounded above by its square. -/
lemma lattice {f : Cube m → ℝ} (hf : Walsh Integral d f) :
    f (fun _ => true) ≤ 𝔼 x, f x ^ 2 := by
  induction m generalizing d with
  | zero =>
    rw [expect_empty]
    obtain ⟨a, ha⟩ := hf
    rw [ha]
    have h : a ≤ a^2 := by
      rcases le_or_gt a 0 with h | h
      · exact h.trans (sq_nonneg a)
      · nlinarith [show 1 ≤ a by omega]
    exact_mod_cast h
  | succ m ih =>
    rw [Walsh] at hf
    rw [expect_sq]
    refine le_trans ?_ (add_le_add (ih hf.1) (ih hf.2.1))
    have h : Fin.cons (α := fun _ : Fin (m+1) => Bool) true (fun _ => true) =
        fun _ => true := by
      ext i
      cases i using Fin.cases <;> simp
    unfold evenPart oddPart
    rw [h]
    exact le_of_eq (by ring)

private lemma mixed_fourth {u v : Cube m → ℝ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : (𝔼 x, u x ^ 4) ≤ A^2) (hv : (𝔼 x, v x ^ 4) ≤ B^2) :
    (𝔼 x, u x ^ 2 * v x ^ 2) ≤ A * B := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => u x ^ 2) (fun x => v x ^ 2)
  simp only [← pow_mul] at h
  exact h.trans (mul_le_mul hu hv (show 0 ≤ (𝔼 x, v x ^ 4) by positivity) (sq_nonneg _))

/-- Fourth-moment form of Bonami's estimate. There is no restriction on
the values of the coefficients. -/
lemma bonami {P : ℝ → Prop} {f : Cube m → ℝ} (hf : Walsh P d f) :
    (𝔼 x, f x ^ 4) ≤ ((3 : ℝ)^d * (𝔼 x, f x ^ 2)) ^ 2 := by
  induction m generalizing d with
  | zero =>
    rw [expect_empty, expect_empty]
    calc
      _ = (f (fun _ => true) ^ 2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _)
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))) _
  | succ m ih =>
    rw [Walsh] at hf
    rw [expect_fourth, expect_sq]
    have hu := ih hf.1
    cases d with
    | zero =>
      rw [hf.2.2 rfl]
      simpa using hu
    | succ d =>
      have hv := ih hf.2.1
      have huv := mixed_fourth (by positivity) (by positivity) hu hv
      refine (add_le_add (add_le_add hu (mul_le_mul_of_nonneg_left huv
        (show (0 : ℝ) ≤ 6 by norm_num))) hv).trans ?_
      simp only [Nat.add_sub_cancel, pow_succ (3 : ℝ)]
      linarith only [sq_nonneg ((3 : ℝ)^d * (𝔼 x, oddPart f x ^ 2))]

private lemma moment_cs {f : Cube m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (p q r : ℕ) (h : p * 2 = q + r) :
    (𝔼 x, f x ^ p) ^ 2 ≤ (𝔼 x, f x ^ q) * (𝔼 x, f x ^ r) := by
  simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (Fintype.card (Cube m) : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => pow_nonneg (hf x) _
  · exact fun x _ => pow_nonneg (hf x) _
  · intro x _
    rw [← pow_mul, h, pow_add]

/-- Interpolate the second moment between the first and fourth moments. -/
lemma second_le_mean_sq {P : ℝ → Prop} {f : Cube m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hw : Walsh P d f) :
    (𝔼 x, f x ^ 2) ≤ ((3 : ℝ)^d * (𝔼 x, f x)) ^ 2 := by
  obtain h0 | hpos := (show 0 ≤ (𝔼 x, f x ^ 2) by positivity).eq_or_lt
  · exact h0.ge.trans (sq_nonneg _)
  have h12 := moment_cs hf 2 1 3 rfl
  simp only [pow_one] at h12
  have h23 := moment_cs hf 3 2 4 rfl
  apply le_of_mul_le_mul_left _ (pow_pos hpos 3)
  calc
    _ = ((𝔼 x, f x ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((𝔼 x, f x) * (𝔼 x, f x ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h12 _
    _ = (𝔼 x, f x) ^ 2 * (𝔼 x, f x ^ 3) ^ 2 := mul_pow _ _ _
    _ ≤ (𝔼 x, f x) ^ 2 * ((𝔼 x, f x ^ 2) * ((3 : ℝ)^d * (𝔼 x, f x ^ 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (h23.trans (mul_le_mul_of_nonneg_left (bonami hw) hpos.le)) (sq_nonneg _)
    _ = _ := by ring

/-- Squared version of the sign test, also valid for degree zero. -/
theorem sign_test_sq {f : Cube m → ℝ} (hf : ∀ x, 0 ≤ f x) (hl : LocalSum d f) :
    f (fun _ => true) ≤ (2 : ℝ)^d * ((3 : ℝ)^d * (𝔼 x, f x))^2 := by
  have h := (lattice hl.walsh).trans (second_le_mean_sq
    (fun x => mul_nonneg (by positivity) (hf x)) hl.walsh)
  rw [← mul_expect] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^d by positivity)
  exact h.trans_eq (by ring)

/-- Lemma 23.2. The denominator is `3^d · 2^(d/2)`. -/
theorem sign_test {f : Cube m → ℝ} (hf : ∀ x, 0 ≤ f x) (hl : LocalSum d f) :
    Real.sqrt (f (fun _ => true)) / ((3 : ℝ)^d * Real.sqrt ((2 : ℝ)^d)) ≤ 𝔼 x, f x := by
  have hmean : 0 ≤ (𝔼 x, f x) := expect_nonneg fun x _ => hf x
  apply (div_le_iff₀ (by positivity)).mpr
  have h := Real.sqrt_le_sqrt (sign_test_sq hf hl)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  exact h.trans_eq (by ring)

end
end Tuza.Signs

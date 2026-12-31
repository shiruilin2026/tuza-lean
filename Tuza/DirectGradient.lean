import Tuza.DirectGradientReplace
import Mathlib.Tactic.FieldSimp

/-! # Lemma 23.4 via simultaneous random sign replacements

Specialize the conditional computation to the replacement probability
3^(-2D)/(2√R). Combining it with the derivative estimate gives the
manuscript's lower bound on the mean of a nonnegative polynomial.
-/

namespace Tuza.DirectGradient
open Finset Tuza.Signs Tuza.Gradient
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {m : ℕ} {F : Finset (Support m)}

/-- The scalar optimization, with b = 3^D, s = √R, and v the sum of
the mean absolute values of the partial derivatives. -/
private lemma choose_probability {b s A v μ : ℝ}
    (hb : 1 ≤ b) (hs : 1 ≤ s) (hA : A ≤ s * b * v)
    (hr : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ μ - ρ * v + b * ρ^2 * A) :
    A ≤ 4 * s^2 * b^3 * μ := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let ρ := 1 / (2 * s * b^2)
  have hρ : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * s * b^2)).mpr
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hs)
      (one_le_pow₀ hb)
  have he : 4 * s^2 * b^3 * (μ - ρ * v + b * ρ^2 * A) =
      4 * s^2 * b^3 * μ - 2 * s * b * v + A := by
    unfold ρ
    field_simp
    ring
  have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * s^2 * b^3) (hr ρ (by positivity) hρ)
  rw [he] at h
  linarith only [h, hA]

/-- Lower bound on the mean in terms of all nonconstant coefficients. -/
lemma coefficients {D : ℕ} {R c : ℝ} {a : Support m → ℝ} (hR : 1 ≤ R)
    (hs : ∀ K ∈ F, K.Nonempty) (hd : ∀ K ∈ F, K.card ≤ D)
    (hr : ∀ i : Fin m, ((F.filter fun K => i ∈ K).card : ℝ) ≤ R)
    (hg : ∀ x, 0 ≤ eval c F a x) :
    mass F a ≤ 4 * R * (3 : ℝ)^(3*D) * c := by
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have h₁ : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  have h := choose_probability (one_le_pow₀ (by norm_num)) h₁ (mass_le a hR hs hd hr)
    (fun _ h₀ h₁ => replacement h₀ h₁ hs hd hg)
  rw [Real.sq_sqrt h₀, ← pow_mul, Nat.mul_comm D 3] at h
  exact h

/-- Lemma 23.4 in the form used after averaging the high-occurrence variables. -/
theorem gradient {D : ℕ} {R c : ℝ} {a : Support m → ℝ} (hR : 1 ≤ R)
    (hs : ∀ K ∈ F, K.Nonempty) (hd : ∀ K ∈ F, K.card ≤ D)
    (hr : ∀ i : Fin m, ((F.filter fun K => i ∈ K).card : ℝ) ≤ R)
    (hg : ∀ x, 0 ≤ eval c F a x) :
    eval c F a (fun _ => true) / (8 * R * (3 : ℝ)^(3*D)) ≤ 𝔼 x, eval c F a x := by
  have hrpos : 0 < R := zero_lt_one.trans_le hR
  have hm : 0 ≤ c := (mean c a hs) ▸ (show 0 ≤ 𝔼 x, eval c F a x from
    expect_nonneg fun x _ => hg x)
  have hc : c ≤ 4 * R * (3 : ℝ)^(3*D) * c :=
    le_mul_of_one_le_left hm (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hR) (one_le_pow₀ (by norm_num)))
  have ha : eval c F a (fun _ => true) ≤ c + mass F a := by
    simp only [eval, chi_true, mul_one, mass]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => le_abs_self _)
  rw [mean c a hs]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [ha, hc, coefficients hR hs hd hr hg]

/-- Lemma 23.4 with coefficients indexed by all subsets. Only the
monomials with a nonzero coefficient count toward `R`. -/
theorem gradient_of_occurrences {D : ℕ} {R : ℝ} {a : Support m → ℝ} {g : Cube m → ℝ}
    (hR : 1 ≤ R) (hd : ∀ I, a I ≠ 0 → I.card ≤ D)
    (hr : ∀ i : Fin m, ((univ.filter fun I : Support m => i ∈ I ∧ a I ≠ 0).card : ℝ) ≤ R)
    (hpoly : ∀ x, g x = ∑ I, a I * chi I x) (hg : ∀ x, 0 ≤ g x) :
    g (fun _ => true) / (8 * R * (3 : ℝ)^(3*D)) ≤ 𝔼 x, g x := by
  let F := ((univ : Finset (Support m)).erase ∅).filter fun I => a I ≠ 0
  have hs (I : Support m) (hi : I ∈ F) : I.Nonempty :=
    nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp hi).1).1
  have hd' (I : Support m) (hi : I ∈ F) : I.card ≤ D := hd I (mem_filter.mp hi).2
  have hr' (i : Fin m) : ((F.filter fun I => i ∈ I).card : ℝ) ≤ R := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hr i)
    intro I hi
    obtain ⟨hI, hii⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, hii, (mem_filter.mp hI).2⟩
  have he : g = eval (a ∅) F a := by
    ext x
    rw [hpoly, ← add_sum_erase _ _ (mem_univ ∅)]
    simp only [eval, chi_empty, mul_one, F, sum_filter]
    congr 1
    apply sum_congr rfl
    intro I _
    by_cases hi : a I = 0 <;> simp [hi]
  rw [he] at hg ⊢
  exact DirectGradient.gradient hR hs hd' hr' hg

end
end Tuza.DirectGradient

import Tuza.Comparison
import Mathlib.Algebra.BigOperators.Fin

/-! # The square-root saving in §23, given local bills -/
namespace Tuza
open Finset
open scoped BigOperators
noncomputable section

/-- Subtracting an integer constant requires no new bit. -/
theorem Signs.LocalSum.sub_nat {m d : ℕ} {f : Signs.Cube m → ℝ}
    (hl : Signs.LocalSum d f) (t : ℕ) :
    Signs.LocalSum d (fun x => f x - (t : ℝ)) := by
  obtain ⟨n, s, g, hs, hg, hf⟩ := hl
  refine ⟨n + 1, Fin.cons ∅ s, Fin.cons (fun _ => -(t : ℤ)) g, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hs i
  · intro i x y h
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hg i x y (by simpa using h)
  · intro x
    dsimp only
    rw [Fin.sum_univ_succ, hf]
    simp [sub_eq_add_neg, add_comm]

def eta (d : ℕ) : ℝ := 1 / (Real.sqrt 2 * (3 ^ d * Real.sqrt (2 ^ d)))

theorem eta_pos (d : ℕ) : 0 < eta d := by unfold eta; positivity

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F : GroupFamily E} {d : ℕ}

namespace Comparison

/-- The additional conclusion needed from the graph construction in Lemma 23.1.
The constant string buys at least three edges per packed triangle. -/
structure Local (C : Comparison H F) (d : ℕ) : Prop where
  local_sum : ∀ i, Signs.LocalSum d fun x => (C.heads i x).bill
  constant : ∀ i, 3 * (nu H : ℝ) ≤ (C.heads i (fun _ => true)).bill

variable {C : Comparison H F}

theorem Local.heads_gain (hL : C.Local d) (h3 : TripleSystem H) :
    (tau H : ℝ) + eta d * Real.sqrt (nu H) ≤ meanBill C.heads := by
  have ht : 20 * (tau H : ℝ) ≤ 49 * (nu H : ℝ) := by
    have h := C.deficit h3
    exact_mod_cast (show 20 * tau H ≤ 49 * nu H by omega)
  apply le_expect univ_nonempty
  intro i _
  let f := fun x => (C.heads i x).bill - (tau H : ℝ)
  have hpos : ∀ x, 0 ≤ f x := fun x => sub_nonneg.mpr (C.heads i x).lower
  have hval : (nu H : ℝ) / 2 ≤ f (fun _ => true) := by
    dsimp [f]
    linarith only [ht, hL.constant i, Nat.cast_nonneg (α := ℝ) (nu H)]
  have hsign := Signs.sign_test hpos ((hL.local_sum i).sub_nat (tau H))
  have hgain : eta d * Real.sqrt (nu H) ≤ 𝔼 x, f x := calc
    _ = Real.sqrt ((nu H : ℝ) / 2) / (3 ^ d * Real.sqrt (2 ^ d)) := by
      rw [Real.sqrt_div (by positivity), eta]
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hval)
      (by positivity : 0 ≤ (3:ℝ) ^ d * Real.sqrt (2 ^ d))).trans hsign
  dsimp only [f] at hgain
  rw [expect_sub_distrib, Fintype.expect_const] at hgain
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp hgain)

/-- Theorem 23.3 with the two nonnegative terms from the last display retained. -/
theorem Local.root (hL : C.Local d) (h3 : TripleSystem H) :
    20 * (tau H : ℝ) + 16 * ((nu H - F.card : ℕ) : ℝ) + C.extra +
    9 * eta d * Real.sqrt (nu H) ≤ 49 * (nu H : ℝ) := by
  rw [mul_assoc 9]
  exact C.weighted h3 (hL.heads_gain h3)

/-- The integer improvement used in the component argument. -/
theorem Local.strict (hL : C.Local d) (h3 : TripleSystem H) (hn : 0 < nu H) :
    20 * tau H + 16 * (nu H - F.card) + 1 ≤ 49 * nu H := by
  have hpos : 0 < 9 * eta d * Real.sqrt (nu H) :=
    mul_pos (mul_pos (by norm_num) (eta_pos d)) (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have h : 20 * (tau H : ℝ) + 16 * ((nu H - F.card : ℕ) : ℝ) < 49 * (nu H : ℝ) := by
    linarith only [hL.root h3, C.extra_nonneg, hpos]
  exact Nat.succ_le_of_lt (by exact_mod_cast h)

end Comparison

/-- Uniformity in the number of vertices, conditional on the construction of
local bills with a single absolute bound on the size of their supports. -/
theorem uniform_root {d : ℕ}
    (build : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ F, ∃ C : Comparison (triangles G) F,
      C.Local d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ F, IsOptimal (triangles G) F ∧
        20 * (coveringNumber G : ℝ) + 16 * ((packingNumber G - F.card : ℕ) : ℝ) +
          c * Real.sqrt (packingNumber G) ≤ 49 * (packingNumber G : ℝ) := by
  refine ⟨9 * eta d, mul_pos (by norm_num) (eta_pos d), ?_⟩
  intro n G
  obtain ⟨F,C,h⟩ := build n G
  refine ⟨F, C.optimal, ?_⟩
  unfold coveringNumber packingNumber
  linarith only [h.root (triangles_triple G), C.extra_nonneg]

end
end Tuza

import Tuza.Occurrences
import Tuza.Root
import Tuza.Support

/-!
# The spread saving and the combined estimate in §23

The comparison is conditional on a construction of local bills with
linearly many terms. The noncrossing support purchase rule is needed
only when both endpoints have positive sign. These hypotheses suffice
for both the square-root and support-radius improvements.
-/

namespace Tuza

open Finset Signs Spread
open scoped BigOperators
noncomputable section

/-- The uniform coefficient of the support radius in Corollary 23.5. -/
def spreadConstant (D : ℕ) (C₁ : ℝ) : ℝ := 9 * rate D C₁

lemma spreadConstant_pos (D : ℕ) (C₁ : ℝ) : 0 < spreadConstant D C₁ :=
  mul_pos (by norm_num) (rate_pos D C₁)

namespace Comparison

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : Comparison (triangles G) F} {D : ℕ} {C₁ : ℝ}

/-- The two inputs from the bill construction. For each auxiliary outcome
the sum has at most `C₁ n` terms. The injection identifies each vertex's
cut bit among all independent bits, which may also include other coins. -/
structure Sparse (C : Comparison (triangles G) F) (D : ℕ) (C₁ : ℝ) : Prop where
  terms : ∀ i, ∃ (k : ℕ) (s : Fin k → Finset (Fin C.m)) (g : Fin k → Cube C.m → ℤ),
    (k : ℝ) ≤ C₁ * packingNumber G ∧
    (∀ j, (s j).card ≤ D) ∧
    (∀ j x y, (∀ l ∈ s j, x l = y l) → g j x = g j y) ∧
    ∀ x, (C.heads i x).bill = ∑ j, (g j x : ℝ)
  buys : ∃ idx : V ↪ Fin C.m, ∀ i x, ∀ e ∈ occupied F,
    (∀ v ∈ e, x (idx v) = true) → e ∈ (C.heads i x).edges

lemma Sparse.localTerms (h : C.Sparse D C₁) (i : Fin (C.aux + 1)) :
    LocalTerms D (C₁ * packingNumber G) (fun x => (C.heads i x).bill) := by
  obtain ⟨k, s, g, hk, hd, hg, hbill⟩ := h.terms i
  exact ⟨k, s, fun j x => (g j x : ℝ), hk, hd,
    fun j x y hxy => congrArg (Int.cast : ℤ → ℝ) (hg j x y hxy), hbill⟩

lemma Sparse.toLocal (h : C.Sparse D C₁) : C.Local D := by
  constructor
  · intro i
    obtain ⟨k, s, g, _, hd, hg, hbill⟩ := h.terms i
    exact ⟨k, s, g, hd, hg, hbill⟩
  · intro i
    obtain ⟨idx, hidx⟩ := h.buys
    have hsub : occupied F ⊆ (C.heads i (fun _ => true)).edges :=
      fun e he => hidx i _ e he fun _ _ => rfl
    have hcard : 3 * nu (triangles G) ≤ (C.heads i (fun _ => true)).edges.card :=
      le_trans (Nat.le_add_right _ _) (C.optimal.support_size.trans (card_le_card hsub))
    exact le_trans (by exact_mod_cast hcard) (C.heads i _).pays

/-- The exceptional coordinates may include non-vertex bits. Pulling them
back to vertices cannot increase their number. -/
lemma Sparse.agreement (h : C.Sparse D C₁) (i : Fin (C.aux + 1))
    (X : Finset (Fin C.m)) (hx : X.card < supportRadius G F) (x : Cube C.m)
    (he : ∀ j, j ∉ X → x j = true) :
    (coveringNumber G : ℝ) + (packingNumber G : ℝ) / 4 ≤ (C.heads i x).bill := by
  obtain ⟨idx, hidx⟩ := h.buys
  let Y := univ.filter fun v => idx v ∈ X
  have hcard : Y.card ≤ X.card :=
    card_le_card_of_injOn idx (fun _ hv => (mem_filter.mp hv).2) idx.injective.injOn
  have ht : 20 * coveringNumber G ≤ 49 * packingNumber G := bound49_of_comparison C
  have hcover : ∀ e ∈ occupied F, (∀ v ∈ e, v ∉ Y) → e ∈ (C.heads i x).edges := by
    intro e hE hall
    apply hidx i x e hE
    intro v hv
    exact he _ fun hmem => hall v hv (mem_filter.mpr ⟨mem_univ _, hmem⟩)
  have hs := C.optimal.agreement_outside (hcard.trans_lt hx) ht hcover
  have hs' : (packingNumber G : ℝ) + 4 * coveringNumber G ≤
      4 * ((C.heads i x).edges.card : ℝ) := by exact_mod_cast hs
  linarith only [hs', (C.heads i x).pays]

/-- Averaging the fixed-auxiliary estimates retains the same gain. -/
lemma Sparse.heads_gain (h : C.Sparse D C₁) (hn : 0 < packingNumber G) :
    (coveringNumber G : ℝ) + rate D C₁ * supportRadius G F ≤ meanBill C.heads := by
  obtain ⟨hr, hr', hn'⟩ := C.optimal.supportRadius_bounds hn
  apply le_expect univ_nonempty
  intro i _
  exact (h.localTerms i).spread hr (hr'.trans hn') (fun x => (C.heads i x).lower)
    (h.agreement i)

/-- Corollary 23.5 with the two additional terms from the comparison. -/
theorem Sparse.spread (h : C.Sparse D C₁) (hn : 0 < packingNumber G) :
    20 * (coveringNumber G : ℝ) + 16 * ((packingNumber G - F.card : ℕ) : ℝ) + C.extra +
      spreadConstant D C₁ * supportRadius G F ≤ 49 * (packingNumber G : ℝ) := by
  rw [spreadConstant, mul_assoc 9]
  exact C.weighted (triangles_triple G) (h.heads_gain hn)

/-- The maximum-degree consequence, with the manuscript's exact coefficient. -/
theorem Sparse.degree [DecidableRel G.Adj] (h : C.Sparse D C₁) (hn : 0 < packingNumber G) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant D C₁ / (80 * G.maxDegree)) * packingNumber G := by
  have hp := C.optimal.packing_le_degree
  have hdeg : 0 < G.maxDegree := by
    by_contra! hzero
    rw [show G.maxDegree = 0 by omega, mul_zero] at hp
    omega
  have hd : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hdeg
  have hp' : (packingNumber G : ℝ) ≤ 4 * supportRadius G F * (G.maxDegree : ℝ) :=
    by exact_mod_cast hp
  have hs : spreadConstant D C₁ / (80 * G.maxDegree) * packingNumber G ≤
      spreadConstant D C₁ * supportRadius G F / 20 := by
    calc
      _ ≤ spreadConstant D C₁ / (80 * G.maxDegree) *
          (4 * supportRadius G F * (G.maxDegree : ℝ)) :=
        mul_le_mul_of_nonneg_left hp' (div_nonneg (spreadConstant_pos D C₁).le (by positivity))
      _ = _ := by field_simp; ring
  rw [sub_mul]
  linarith only [hs, h.spread hn, C.extra_nonneg,
    Nat.cast_nonneg (α := ℝ) (packingNumber G - F.card)]

/-- The two improvements can be taken for the same optimal family, with
the larger of the two gains, including when there are no triangles. -/
theorem Sparse.combined (h : C.Sparse D C₁) :
    20 * (coveringNumber G : ℝ) + 16 * ((packingNumber G - F.card : ℕ) : ℝ) + C.extra +
      max (9 * eta D * Real.sqrt (packingNumber G))
        (spreadConstant D C₁ * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) := by
  rw [← max_add_add_left]
  refine max_le (h.toLocal.root (triangles_triple G)) ?_
  by_cases hn : 0 < packingNumber G
  · exact h.spread hn
  · have hr : supportRadius G F = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact supportRadius_le (X := ∅) (by omega)
    have hroot := h.toLocal.root (triangles_triple G)
    change 20 * (coveringNumber G : ℝ) + 16 * ((packingNumber G - F.card : ℕ) : ℝ) +
      C.extra + 9 * eta D * Real.sqrt (packingNumber G) ≤ 49 * (packingNumber G : ℝ) at hroot
    simpa [hr, show packingNumber G = 0 by omega] using hroot

end Comparison

/-- The constant is absolute when the local description uses uniform
bounds on the number of bits per term and the number of terms per triangle. -/
theorem uniform_spread {D : ℕ} {C₁ : ℝ}
    (build : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < packingNumber G →
      ∃ F, ∃ C : Comparison (triangles G) F, C.Sparse D C₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < packingNumber G →
      ∃ F, IsOptimal (triangles G) F ∧
        20 * (coveringNumber G : ℝ) + 16 * ((packingNumber G - F.card : ℕ) : ℝ) +
          c₁ * supportRadius G F ≤ 49 * (packingNumber G : ℝ) := by
  refine ⟨spreadConstant D C₁, spreadConstant_pos D C₁, ?_⟩
  intro n G hn
  obtain ⟨F, C, h⟩ := build n G hn
  exact ⟨F, C.optimal, by linarith only [h.spread hn, C.extra_nonneg]⟩

end
end Tuza

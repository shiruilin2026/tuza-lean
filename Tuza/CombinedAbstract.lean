import Tuza.AbstractBound

/-! # The three savings in the revised abstract

The three estimates hold for the same graph and have the same leading
term. Taking their minimum retains the largest saving. Positive packing
number ensures a positive denominator in the maximum-degree estimate.
-/
namespace Tuza
open Components
universe u

/-- The uniform component, square-root and degree savings from §23. -/
theorem combined_abstract_bound :
    ∃ c c₁ : ℝ, 0 < c ∧ 0 < c₁ ∧
      c = 9 * eta 21 ∧ c₁ = spreadConstant 21 30 ∧
      ∀ (V : Type u) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        0 < packingNumber G →
        20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
          max (kappa G : ℝ) (max (c * Real.sqrt (packingNumber G))
            (c₁ * packingNumber G / (4 * G.maxDegree))) := by
  obtain ⟨c,c₁,hc,hc₁,eq,eq₁,h⟩ := Manuscript.all_graphs.{u}
  refine ⟨c,c₁,hc,hc₁,eq,eq₁,?_⟩
  intro V _ _ G _ hn
  obtain ⟨_,_,hκ,hr,_,hs⟩ := h V G
  obtain ⟨O,B,N,_,_,_,_,_,_,hsupp,_⟩ := hs hn
  have hcomp : 20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      kappa G ≤ 49 * (packingNumber G : ℝ) := by exact_mod_cast hκ
  have hd : 0 ≤ (deficit (triangles G) : ℝ) := Nat.cast_nonneg _
  have hp := N.optimal.packing_le_degree
  have hΔ : 0 < G.maxDegree := by
    by_contra! hz
    rw [show G.maxDegree = 0 by omega,mul_zero] at hp
    exact hn.not_ge hp
  have hΔ' : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hp' : (packingNumber G : ℝ) ≤ 4 * supportRadius G (B ∪ O) * (G.maxDegree : ℝ) :=
    by exact_mod_cast hp
  have hdeg : c₁ * packingNumber G / (4 * G.maxDegree) ≤ c₁ * supportRadius G (B ∪ O) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * G.maxDegree)).mpr
    exact (mul_le_mul_of_nonneg_left hp' hc₁.le).trans_eq (by ring)
  rw [le_sub_comm]
  exact max_le (by linarith only [hcomp,hd])
    (max_le (by linarith only [hr,hd]) (by linarith only [hsupp,hdeg,hd]))

end Tuza

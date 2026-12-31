import Tuza.DuoNoBookComponents

/-! # Theorem 23.3 and Corollary 23.5 for graphs without extended books

The constants are uniform in the vertex type and the graph.
For a graph with no four-clique, every optimal family has the support-radius bound.
-/
namespace Tuza
open Finset Sym2 Components
noncomputable section
universe u

/-- Theorem 23.3 on the class excluding extended books. -/
theorem no_book_theorem_23_3 :
    ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      (∀ f d, ¬ExtendedBook G f d) →
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - c * Real.sqrt (packingNumber G) := by
  refine ⟨9 * eta 21,rootConstant21_pos,?_⟩
  intro V _ _ G hn
  exact no_book_root hn

/-- The normalized support and the maximum-degree bound use a common absolute constant. -/
theorem no_book_corollary_23_5 :
    ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      (∀ f d, ¬ExtendedBook G f d) → 0 < packingNumber G →
      (∃ O B, NormalBlocks G O B ∧
        20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
          16 * (deficit (triangles G) : ℝ) - c₁ * supportRadius G (B ∪ O)) ∧
      (∀ [DecidableRel G.Adj], (coveringNumber G : ℝ) ≤
        (49/20 - c₁/(80 * G.maxDegree)) * packingNumber G) := by
  refine ⟨spreadConstant 21 11,spreadConstant_pos 21 11,?_⟩
  intro V _ _ G hn hp
  exact ⟨no_book_spread hn hp,by intro _; exact no_book_degree hn⟩

/-- Theorem 23.3 on the four-clique-free class. -/
theorem cliqueFree_theorem_23_3 :
    ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 4 →
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - c * Real.sqrt (packingNumber G) := by
  refine ⟨9 * eta 21,rootConstant21_pos,?_⟩
  intro V _ _ G hk
  exact cliqueFree_root hk

/-- Corollary 23.5 for every optimal family in a four-clique-free graph. -/
theorem cliqueFree_corollary_23_5 :
    ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (V : Type u) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 4 →
      (∀ F, IsOptimal (triangles G) F →
        20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
          16 * (deficit (triangles G) : ℝ) - c₁ * supportRadius G F) ∧
      (∀ [DecidableRel G.Adj], (coveringNumber G : ℝ) ≤
        (49/20 - c₁/(80 * G.maxDegree)) * packingNumber G) := by
  refine ⟨spreadConstant 21 11,spreadConstant_pos 21 11,?_⟩
  intro V _ _ G hk
  exact ⟨fun _ h => h.cliqueFree_spread hk,by intro _; exact cliqueFree_degree hk⟩

end
end Tuza

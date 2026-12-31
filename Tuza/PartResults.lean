import Tuza.GlueBlocks
import Tuza.PartSpread

/-! # The support-radius and degree conclusions on mixed triangle components -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

/-- The selected optimum is normalized on the whole graph, including
when distinct components meet at a vertex. -/
theorem component_spread170127 (H : ∀ J ∈ parts (triangles G), Strict170127 J) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  choose! O B hn ht using fun J hj => strict_spread170127 hj (H J hj)
  exact ⟨_,_,normal_parts O B hn, parts_spread O B hn ht⟩

theorem component_degree170127 [DecidableRel G.Adj] (H : ∀ J ∈ parts (triangles G), Strict170127 J) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 11 / (80 * G.maxDegree)) * packingNumber G := by
  by_cases hpos : 0 < packingNumber G
  case neg =>
    have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  obtain ⟨O,B,N,h⟩ := component_spread170127 H
  have hp := N.optimal.packing_le_degree
  have hdeg : 0 < G.maxDegree := by
    by_contra! hzero
    rw [show G.maxDegree = 0 by omega,mul_zero] at hp
    omega
  have hd : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hdeg
  have hp' : (packingNumber G : ℝ) ≤ 4 * supportRadius G (B ∪ O) * (G.maxDegree : ℝ) :=
    by exact_mod_cast hp
  have hs : spreadConstant 21 11 / (80 * G.maxDegree) * packingNumber G ≤
      spreadConstant 21 11 * supportRadius G (B ∪ O) / 20 := by
    calc
      _ ≤ spreadConstant 21 11 / (80 * G.maxDegree) *
          (4 * supportRadius G (B ∪ O) * (G.maxDegree : ℝ)) :=
        mul_le_mul_of_nonneg_left hp' (div_nonneg (spreadConstant_pos 21 11).le (by positivity))
      _ = _ := by field_simp; ring
  rw [sub_mul]
  linarith only [hs,h,Nat.cast_nonneg (α := ℝ) (deficit (triangles G))]

end
end Tuza

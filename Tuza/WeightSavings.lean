import Tuza.WeightBound

/-! # Square-root and degree bounds from a small weighted packing -/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Edges V}

def SparseWeight (G : SimpleGraph V) : Prop :=
  (packingWeight G : ℝ)/2 ≤ 36/25 * eta 21 * Real.sqrt (packingNumber G)

theorem SparseWideRegion.to_weight (H : SparseWideRegion G) : SparseWeight G := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (weight_comparison G)
  push_cast at hc
  unfold SparseWeight
  unfold SparseWideRegion at H
  linarith only [H,hc]

theorem SparseWeight.combined (H : SparseWeight G) (hp : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
        max (9 * eta 21 * Real.sqrt (packingNumber G))
          (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) := by
  have hn : (triangles G).Nonempty := by
    by_contra hh
    have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hh ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    exact hp.not_ge ((elementary_bounds G).1.trans hc)
  obtain ⟨T,ht⟩ := hn
  obtain ⟨v,_⟩ := (mem_triangles G).mp ht
  let _ : Nonempty V := ⟨v⟩
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := h.normalized inferInstance
  refine ⟨O,B,N,N.packing_bills.absorb N.optimal ?_⟩
  unfold SparseWeight at H
  rw [mul_assoc (36/25 : ℝ)] at H
  unfold bonus
  exact H.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

theorem SparseWeight.strict (H : SparseWeight G) (hp : 0 < packingNumber G) :
    20 * coveringNumber G + 16 * deficit (triangles G) + 1 ≤ 49 * packingNumber G := by
  have hr : 0 < 9 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  obtain ⟨O,B,N,ht⟩ := H.combined hp
  rw [←max_add_add_left] at ht
  have hh : 20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) <
      49 * (packingNumber G : ℝ) := by linarith only [(max_le_iff.mp ht).1,hr]
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem SparseWeight.bound (H : SparseWeight G) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · exact le_of_lt (H.strict hp)
  have := bound3022915_deficit G
  omega

theorem SparseWeight.spread (H : SparseWeight G) (hp : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  obtain ⟨O,B,N,h⟩ := H.combined hp
  rw [← max_add_add_left] at h
  exact ⟨O,B,N,by linarith only [(max_le_iff.mp h).2]⟩

theorem SparseWeight.degree [DecidableRel G.Adj] (H : SparseWeight G) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 11 / (80 * G.maxDegree)) * packingNumber G := by
  by_cases hpos : 0 < packingNumber G
  case neg =>
    have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  obtain ⟨O,B,N,h⟩ := H.spread hpos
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


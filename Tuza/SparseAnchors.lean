import Tuza.ExcessSavings

/-! # Full conclusions of §23 when the packing in the anchor region is small -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


def SparseAnchors (G : SimpleGraph V) : Prop :=
  30 * (nu (anchorRegion G) : ℝ) ≤ 36/25 * eta 21 * Real.sqrt (packingNumber G)

theorem SparseAnchors.combined (H : SparseAnchors G) (hp : 0 < packingNumber G) :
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
  refine ⟨O,B,N,N.region_bills.absorb N.optimal ?_⟩
  unfold SparseAnchors at H
  rw [mul_assoc] at H
  unfold bonus
  exact H.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

theorem SparseAnchors.strict (H : SparseAnchors G) (hp : 0 < packingNumber G) :
    20 * coveringNumber G + 16 * deficit (triangles G) + 1 ≤ 49 * packingNumber G := by
  have hr : 0 < 9 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  have hh : 20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) <
      49 * (packingNumber G : ℝ) := by linarith only [sparse_anchor_root H,hr]
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem SparseAnchors.bound (H : SparseAnchors G) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · exact le_of_lt (H.strict hp)
  have := bound3022915_deficit G
  omega

theorem SparseAnchors.spread (H : SparseAnchors G) (hp : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  obtain ⟨O,B,N,h⟩ := H.combined hp
  rw [← max_add_add_left] at h
  exact ⟨O,B,N,by linarith only [(max_le_iff.mp h).2]⟩

theorem SparseAnchors.degree [DecidableRel G.Adj] (H : SparseAnchors G) :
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

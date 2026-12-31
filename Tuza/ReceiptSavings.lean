import Tuza.ReceiptComponents

/-! # Full conclusions of §23 from the two packing numbers -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}


def SparseWideRegion (G : SimpleGraph V) : Prop :=
  31/2 * (nu (anchorRegion G) : ℝ) + 29/2 * nu (wideRegion G) ≤ 36/25 * eta 21 * Real.sqrt (packingNumber G)

theorem wide_le_anchor (G : SimpleGraph V) : nu (wideRegion G) ≤ nu (anchorRegion G) := by
  obtain ⟨P,hP,hc⟩ := exists_packing (wideRegion G)
  exact hc.ge.trans (show IsPacking (anchorRegion G) P from
    ⟨hP.1.trans (filter_subset _ _),hP.2⟩).card_le

theorem SparseAnchors.to_wide (H : SparseAnchors G) : SparseWideRegion G := by
  unfold SparseWideRegion
  unfold SparseAnchors at H
  linarith only [H,(Nat.cast_le (α := ℝ)).mpr (wide_le_anchor G)]

theorem SparseWideRegion.combined (H : SparseWideRegion G) (hp : 0 < packingNumber G) :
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
  refine ⟨O,B,N,N.wide_bills.absorb N.optimal ?_⟩
  unfold SparseWideRegion at H
  rw [mul_assoc (36/25 : ℝ)] at H
  unfold bonus
  exact H.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

theorem SparseWideRegion.strict (H : SparseWideRegion G) (hp : 0 < packingNumber G) :
    20 * coveringNumber G + 16 * deficit (triangles G) + 1 ≤ 49 * packingNumber G := by
  have hr : 0 < 9 * eta 21 * Real.sqrt (packingNumber G) := by
    unfold eta
    positivity
  obtain ⟨O,B,N,ht⟩ := H.combined hp
  rw [←max_add_add_left] at ht
  have hh : 20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) <
      49 * (packingNumber G : ℝ) := by linarith only [(max_le_iff.mp ht).1,hr]
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem SparseWideRegion.bound (H : SparseWideRegion G) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · exact le_of_lt (H.strict hp)
  have := bound3022915_deficit G
  omega

theorem SparseWideRegion.spread (H : SparseWideRegion G) (hp : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  obtain ⟨O,B,N,h⟩ := H.combined hp
  rw [← max_add_add_left] at h
  exact ⟨O,B,N,by linarith only [(max_le_iff.mp h).2]⟩

theorem SparseWideRegion.degree [DecidableRel G.Adj] (H : SparseWideRegion G) :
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

theorem wide_region_four (G : SimpleGraph V) :
    320 * coveringNumber G + 256 * deficit (triangles G) + 4 * kappa G ≤
      784 * packingNumber G + 34 * nu (anchorRegion G) + 26 * nu (wideRegion G) := by
  have d := decomposition (triangles G)
  have hs (I) (hi : I ∈ parts (triangles G)) :
      320 * tau I + 256 * deficit I + 4 ≤ 784 * nu I + 34 * nu (anchorRegion (graphOf I)) + 26 * nu (wideRegion (graphOf I)) := by
    obtain ⟨t,ht⟩ := d.nonempty I hi
    have hp : IsPacking I {t} := by simp [IsPacking,ht]
    have hn : 0 < packingNumber (graphOf I) := by
      rw [packingNumber,d.recover hi]
      exact (show 1 ≤ nu I by simpa using hp.card_le)
    have h₁ := wide_region_strict hn
    have h₂ := anchor_region_strict hn
    simp only [coveringNumber,packingNumber,d.recover hi] at h₁ h₂
    by_cases hh : nu (anchorRegion (graphOf I)) ≤ nu (wideRegion (graphOf I)) <;> omega
  have ht := sum_le_sum hs
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_comm _ 4] at ht
  rw [coveringNumber,packingNumber,kappa,d.tau_sum (triangles_triple G),
    d.nu_sum (triangles_triple G),d.deficit_sum (triangles_triple G)]
  exact ht.trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (anchor_packing_sum G)))
    (Nat.mul_le_mul_left _ (wide_packing_sum G)))

theorem wide_four_criterion (h : 34 * nu (anchorRegion G) + 26 * nu (wideRegion G) ≤
    256 * deficit (triangles G) + 4 * kappa G + 15) : Bound49 G := by
  have := wide_region_four G
  unfold Bound49
  omega

end
end Tuza


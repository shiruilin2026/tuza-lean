import Tuza.DuoNoBookAccount

/-! # The square-root and support-radius bounds for graphs without extended books

The support radius is taken for the same normalized optimum throughout.
The constants are the manuscript's with support size 21 and term bound 11ν.
-/
namespace Tuza
open Finset Sym2 Components
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B F : GroupFamily (Sym2 V)}

theorem rootConstant21_pos : 0 < 9 * eta 21 :=
  mul_pos (by norm_num) (eta_pos _)

private theorem nonempty_of_packing (hn : 0 < packingNumber G) : Nonempty V := by
  have ht : (triangles G).Nonempty := by
    by_contra hh
    have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hh ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    exact hn.not_ge ((elementary_bounds G).1.trans hc)
  obtain ⟨t,ht⟩ := ht
  obtain ⟨v,_⟩ := (mem_triangles G).mp ht
  exact ⟨v⟩

theorem NormalBlocks.no_book_combined (N : NormalBlocks G O B)
    (hn : ∀ f d, ¬ExtendedBook G f d) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) := by
  by_cases hpos : 0 < packingNumber G
  case neg =>
    have hz : supportRadius G (B ∪ O) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact supportRadius_le (X := ∅) (by omega)
    have hc := (elementary_bounds G).2
    have hd : deficit (triangles G) = 0 := by
      rw [deficit_eq N.optimal]
      change packingNumber G - _ = 0
      omega
    simp [hd,hz,show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  let _ := nonempty_of_packing hpos
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y (nonempty_of_packing hpos)
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  have hr' : C.release.card = (supplement G O).card :=
    (congrArg card hr).trans (card_image_of_injOn Y.inj)
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr',Nat.cast_add] at hs
  linarith only [N.no_book_retained hb hm (C.distinct_of_sources N.optimal.feasible Y hr)
    X hn,hs,Nat.cast_nonneg (α := ℝ) X.sites.card]

theorem no_book_combined (hn : ∀ f d, ¬ExtendedBook G f d) (hpos : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
        max (9 * eta 21 * Real.sqrt (packingNumber G))
          (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) := by
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := h.normalized (nonempty_of_packing hpos)
  exact ⟨O,B,N,N.no_book_combined hn⟩

/-- Theorem 23.3 for graphs with no extended book, including graphs with no triangles. -/
theorem no_book_root (hn : ∀ f d, ¬ExtendedBook G f d) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  by_cases hpos : 0 < packingNumber G
  · obtain ⟨_,_,_,h⟩ := no_book_combined hn hpos
    rw [← max_add_add_left] at h
    linarith only [(max_le_iff.mp h).1]
  have hc := (Nat.cast_le (α := ℝ)).mpr (without_extended_book hn)
  push_cast at hc
  rw [show packingNumber G = 0 by omega] at hc ⊢
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero] at hc ⊢
  linarith only [hc]

/-- Corollary 23.5 for the normalized optimum. -/
theorem no_book_spread (hn : ∀ f d, ¬ExtendedBook G f d) (hpos : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  obtain ⟨O,B,N,h⟩ := no_book_combined hn hpos
  rw [← max_add_add_left] at h
  exact ⟨O,B,N,by linarith only [(max_le_iff.mp h).2]⟩

/-- The maximum-degree consequence with precisely the factor 1/(80Δ). -/
theorem no_book_degree [DecidableRel G.Adj] (hn : ∀ f d, ¬ExtendedBook G f d) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 11 / (80 * G.maxDegree)) * packingNumber G := by
  by_cases hpos : 0 < packingNumber G
  case neg =>
    have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  obtain ⟨O,B,N,h⟩ := no_book_spread hn hpos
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

theorem no_book_strict (hn : ∀ f d, ¬ExtendedBook G f d) (hpos : 0 < packingNumber G) :
    20 * coveringNumber G + 16 * deficit (triangles G) + 1 ≤ 49 * packingNumber G := by
  have hgain := mul_pos rootConstant21_pos
    (Real.sqrt_pos.mpr (show 0 < (packingNumber G : ℝ) by exact_mod_cast hpos))
  have ht : 20 * (coveringNumber G : ℝ) + 16 * deficit (triangles G) <
      49 * (packingNumber G : ℝ) := by linarith only [hgain,no_book_root hn]
  exact Nat.succ_le_of_lt (by exact_mod_cast ht)

end
end Tuza

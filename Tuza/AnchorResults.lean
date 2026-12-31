import Tuza.AnchorBills

/-! # Lemma 23.1 and both analytic consequences without anchored books -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

variable {O B : GroupFamily (Sym2 V)}

private theorem vertices_of_packing (hn : 0 < packingNumber G) : Nonempty V := by
  have ht : (triangles G).Nonempty := by
    by_contra hh
    have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hh ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    exact hn.not_ge ((elementary_bounds G).1.trans hc)
  obtain ⟨t,ht⟩ := ht
  obtain ⟨v,_⟩ := (mem_triangles G).mp ht
  exact ⟨v⟩

theorem NormalBlocks.paper_bills_no_anchor [Nonempty V] (N : NormalBlocks G O B)
    (hn : ∀ f d, ¬AnchoredBook G f d) : PaperBills G (B ∪ O) 0 := by
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y inferInstance
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  exact N.anchor_bills hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
    ((congrArg card hr).trans (card_image_of_injOn Y.inj)) hn

theorem no_anchor_bills (hn : ∀ f d, ¬AnchoredBook G f d) (hp : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧ PaperBills G (B ∪ O) 0 := by
  let _ := vertices_of_packing hp
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := h.normalized inferInstance
  exact ⟨O,B,N,N.paper_bills_no_anchor hn⟩

theorem without_anchored_book (hn : ∀ f d, ¬AnchoredBook G f d) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_cases hp : 0 < packingNumber G
  · obtain ⟨_,_,_,h⟩ := no_anchor_bills hn hp
    exact h.target
  have := thirteen_fifths_deficit G
  omega

theorem no_anchor_combined (hn : ∀ f d, ¬AnchoredBook G f d) (hpos : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
        max (9 * eta 21 * Real.sqrt (packingNumber G))
          (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) := by
  obtain ⟨O,B,N,h⟩ := no_anchor_bills hn hpos
  exact ⟨O,B,N,h.savings N.optimal⟩

/-- Theorem 23.3 for graphs with no anchored book, including graphs with no triangles. -/
theorem no_anchor_root (hn : ∀ f d, ¬AnchoredBook G f d) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  by_cases hpos : 0 < packingNumber G
  · obtain ⟨_,_,_,h⟩ := no_anchor_combined hn hpos
    rw [← max_add_add_left] at h
    linarith only [(max_le_iff.mp h).1]
  have hc := (Nat.cast_le (α := ℝ)).mpr (without_anchored_book hn)
  push_cast at hc
  rw [show packingNumber G = 0 by omega] at hc ⊢
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero] at hc ⊢
  linarith only [hc]

/-- Corollary 23.5 for the normalized optimum. -/
theorem no_anchor_spread (hn : ∀ f d, ¬AnchoredBook G f d) (hpos : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  obtain ⟨O,B,N,h⟩ := no_anchor_combined hn hpos
  rw [← max_add_add_left] at h
  exact ⟨O,B,N,by linarith only [(max_le_iff.mp h).2]⟩

/-- The maximum-degree consequence with precisely the factor 1/(80Δ). -/
theorem no_anchor_degree [DecidableRel G.Adj] (hn : ∀ f d, ¬AnchoredBook G f d) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 11 / (80 * G.maxDegree)) * packingNumber G := by
  by_cases hpos : 0 < packingNumber G
  case neg =>
    have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  obtain ⟨O,B,N,h⟩ := no_anchor_spread hn hpos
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

theorem no_anchor_strict (hn : ∀ f d, ¬AnchoredBook G f d) (hpos : 0 < packingNumber G) :
    20 * coveringNumber G + 16 * deficit (triangles G) + 1 ≤ 49 * packingNumber G := by
  have hgain := mul_pos rootConstant21_pos
    (Real.sqrt_pos.mpr (show 0 < (packingNumber G : ℝ) by exact_mod_cast hpos))
  have ht : 20 * (coveringNumber G : ℝ) + 16 * deficit (triangles G) <
      49 * (packingNumber G : ℝ) := by linarith only [hgain,no_anchor_root hn]
  exact Nat.succ_le_of_lt (by exact_mod_cast ht)

end
end Tuza


import Tuza.RebateComponents
import Tuza.PartResults

/-! # Both analytic consequences of the refined component bound -/
namespace Tuza
open Finset Components
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

omit [Fintype V] in
theorem small_strict3022915
    (h : 20 * rounded3022915 J + 16 * deficit J < 49 * nu J) :
    nu J ≤ 44 := by
  have hb := (best_optimal J).deficit_le_books
  rw [← deficit_eq (best_optimal J)] at hb
  have hc : (books (best J)).card ≤ (best J).card := card_le_card (filter_subset _ _)
  have hd : 4 * deficit J ≤ nu J := by
    rw [deficit] at hb ⊢
    omega
  have hh : 3022915 * nu J - 1010773 * deficit J < (rounded3022915 J + 1) * 1219480 := by
    rw [← Nat.div_lt_iff_lt_mul (by decide : 0 < 1219480)]
    exact Nat.lt_succ_self _
  omega

private theorem unit_root3022915 {n : ℕ} (hn : n ≤ 44) :
    9 * eta 21 * Real.sqrt n ≤ 1 := by
  have hq : Real.sqrt n ≤ 7 := (Real.sqrt_le_left (by norm_num)).mpr (by
    have hh : (n : ℝ) ≤ 44 := by exact_mod_cast hn
    linarith only [hh])
  have h₂ : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₃ : 1 ≤ Real.sqrt (2^21) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
  have hc : 9 * eta 21 ≤ 1/7 := by
    rw [eta,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₄ := mul_le_mul h₂ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 3^21))
      (by positivity) (by positivity)
    exact le_trans (by norm_num : (9:ℝ) * 1 ≤ 1/7 * (1 * (3^21 * 1)))
      (mul_le_mul_of_nonneg_left h₄ (by norm_num))
  exact (mul_le_mul hc hq (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

omit [Fintype V] in
private theorem rebate_parts_sqrt (A : GroupFamily (Sym2 V)) :
    Real.sqrt (∑ J ∈ A, (nu J : ℝ)) ≤ ∑ J ∈ A, Real.sqrt (nu J) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert J A hn ih =>
    rw [sum_insert hn,sum_insert hn]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [Real.sqrt_le_left (by positivity),add_sq,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith only [show (0:ℝ) ≤ 2 * Real.sqrt (nu J) *
      Real.sqrt (∑ I ∈ A, (nu I : ℝ)) by positivity]

/-- Theorem 23.3 with its original constant, permitting components with
anchored books satisfying the rounded arithmetic test. -/
theorem component_root3022915 (H : ∀ J ∈ parts (triangles G), Strict3022915 J) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta 21 * Real.sqrt (packingNumber G) := by
  have hd := decomposition (triangles G)
  have h (J) (hj : J ∈ parts (triangles G)) :
      20 * (tau J : ℝ) + 16 * (deficit J : ℝ) + 9 * eta 21 * Real.sqrt (nu J)
        ≤ 49 * (nu J : ℝ) := by
    rcases H J hj with hn|hn
    · have hu := no_anchor_root hn
      rw [coveringNumber,packingNumber,component_triangles hj] at hu
      linarith only [hu]
    have ht := (Nat.cast_le (α := ℝ)).mpr (component_strict3022915 hj (H J hj))
    push_cast at ht
    linarith only [ht,unit_root3022915 (small_strict3022915 hn)]
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  rw [coveringNumber,packingNumber,hd.tau_sum (triangles_triple G),
    hd.nu_sum (triangles_triple G),hd.deficit_sum (triangles_triple G)]
  push_cast
  linarith only [hs,mul_le_mul_of_nonneg_left (rebate_parts_sqrt (parts (triangles G)))
    rootConstant21_pos.le]


theorem strict_spread3022915 (hj : J ∈ parts (triangles G)) (hs : Strict3022915 J) :
    ∃ O B, NormalBlocks (graphOf J) O B ∧
      20 * (tau J : ℝ) + 16 * (deficit J : ℝ) +
        spreadConstant 21 11 * supportRadius (graphOf J) (B ∪ O) ≤ 49 * (nu J : ℝ) := by
  obtain ⟨t,ht⟩ := (decomposition (triangles G)).nonempty J hj
  have hp : 0 < packingNumber (graphOf J) := by
    have hpack : IsPacking J {t} := by simp [IsPacking,ht]
    rw [packingNumber,component_triangles hj]
    exact (show 1 ≤ nu J by simpa using hpack.card_le)
  rcases hs with hn|ht'
  · obtain ⟨O,B,N,h⟩ := no_anchor_spread hn hp
    rw [coveringNumber,packingNumber,component_triangles hj] at h
    exact ⟨O,B,N,by linarith only [h]⟩
  obtain ⟨F,h⟩ := exists_optimal (triangles (graphOf J))
  obtain ⟨v,_⟩ := (mem_triangles G).mp ((decomposition (triangles G)).subset hj ht)
  obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
  refine ⟨O,B,N,?_⟩
  obtain ⟨_,ha,hb⟩ := N.optimal.supportRadius_bounds hp
  have hu : (supportRadius (graphOf J) (B ∪ O) : ℝ) ≤ 44 := by
    rw [packingNumber,component_triangles hj] at ha hb
    exact_mod_cast ha.trans (hb.trans (small_strict3022915 ht'))
  have hc : spreadConstant 21 11 * 44 ≤ 1 := by
    norm_num [spreadConstant, Spread.rate, Spread.budget, max_def]
  have hm := (Nat.cast_le (α := ℝ)).mpr (component_strict3022915 hj (.inr ht'))
  push_cast at hm
  linarith only [hm, hc, mul_le_mul_of_nonneg_left hu (spreadConstant_pos 21 11).le]

/-- The selected optimum is normalized on the whole graph, including
when distinct components meet at a vertex. -/
theorem component_spread3022915 (H : ∀ J ∈ parts (triangles G), Strict3022915 J) :
    ∃ O B, NormalBlocks G O B ∧
      20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
        16 * (deficit (triangles G) : ℝ) - spreadConstant 21 11 * supportRadius G (B ∪ O) := by
  choose! O B hn ht using fun J hj => strict_spread3022915 hj (H J hj)
  exact ⟨_,_,normal_parts O B hn, parts_spread O B hn ht⟩

theorem component_degree3022915 [DecidableRel G.Adj] (H : ∀ J ∈ parts (triangles G), Strict3022915 J) :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant 21 11 / (80 * G.maxDegree)) * packingNumber G := by
  by_cases hpos : 0 < packingNumber G
  case neg =>
    have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  obtain ⟨O,B,N,h⟩ := component_spread3022915 H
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


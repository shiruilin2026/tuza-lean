import Tuza.MatchingCut
import Tuza.Components
import Mathlib.Data.Sym.Card

/-!
# A second cut on the endpoints of a maximal matching

The same matching gives two estimates. Forcing each matched pair to
cross helps when the matching is large. When it is small, put all its
endpoints on one side of the cut. Every uncorrected edge then crosses or
lies entirely on this small side. Combining the two estimates improves
the unconditional square-root term.
-/

namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O A L R M : Finset (Sym2 V)} {F : GroupFamily (Sym2 V)}

/-- Aside from the three special lists, the cut needs only edges having
both endpoints in `X`. -/
theorem Cut.endpoint_cut (h : Cut.Pattern G O A L R) {X : Finset V}
    (hx : ∀ e ∈ (O \ A) \ L, ∃ v ∈ X, v ∈ e) :
    coveringNumber G ≤ A.card + L.card + R.card + X.card.choose 2 := by
  let x (v : V) := decide (v ∈ X)
  have hs : Cut.purchase G O A L R x ⊆
      (A ∪ L ∪ R) ∪ X.offDiag.image Sym2.mk.uncurry := by
    intro e he
    by_cases hmem : e ∈ A ∪ L ∪ R
    · exact mem_union_left _ hmem
    have heg := Cut.purchase_edges G O A L R x he
    have hm := (Cut.mem_purchase heg x).mp he
    simp only [mem_union, not_or] at hmem
    obtain ⟨ho,hx'⟩ := (hm.resolve_left hmem.1.1).resolve_right (by tauto)
    obtain ⟨v,hv,hve⟩ := hx e (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ho,hmem.1.1⟩,hmem.1.2⟩)
    apply mem_union_right
    induction e using Sym2.ind with | h u w =>
    have hne := (show G.Adj u w from heg).ne
    have heq : x u = x w := by simpa using hx'
    have hu : u ∈ X ↔ w ∈ X := by simpa [x] using congrArg (fun b => b = true) heq
    rcases Sym2.mem_iff.mp hve with rfl|rfl
    · exact mem_image.mpr ⟨(_, _), mem_offDiag.mpr ⟨hv, hu.mp hv, hne⟩, rfl⟩
    · exact mem_image.mpr ⟨(_, _), mem_offDiag.mpr ⟨hu.mpr hv, hv, hne⟩, rfl⟩
  have hcard : (A ∪ L ∪ R).card ≤ A.card + L.card + R.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [← Sym2.card_image_offDiag]
  exact (Cut.covers h x).tau_le.trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right hcard _)))

/-- Joint estimates from the randomized and deterministic uses of one matching. -/
theorem IsOptimal.two_matching_cuts (h : IsOptimal (triangles G) F) (hn : 0 < packingNumber G) :
    ∃ m : ℕ, 0 < m ∧ 20 * coveringNumber G + 7 * m ≤ 54 * packingNumber G ∧
      24 * coveringNumber G + 9 * m ≤ 63 * packingNumber G + 2 * m^2 := by
  obtain ⟨A,L,R,hpat,hsub,hc⟩ := h.basic_lists hn
  obtain ⟨M, hm, hM, hmax⟩ := Cut.maximal_matching (((extended G F) \ A) \ L)
  have hm' : M ⊆ extended G F \ A := hm.trans sdiff_subset
  have hl : Disjoint L M := disjoint_left.mpr fun _ he hmem => (mem_sdiff.mp (hm hmem)).2 he
  have hcut := hM.bound hpat hsub hm' hl
  have hsize := (Cut.endpoint_cut hpat hmax).trans
    (Nat.add_le_add_left (Nat.choose_le_choose 2 (Cut.endpoints_card M)) _)
  have hchoose : (2 * M.card).choose 2 + M.card = 2 * M.card^2 := by
    rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one,
      show 2 * M.card * (2 * M.card) = 4 * M.card^2 by ring]
    have : M.card ≤ M.card^2 := by nlinarith [Nat.zero_le M.card]
    omega
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have ha : (books F).card ≤ F.card := card_filter_le _ _
  have ho := card_le_card (show occupied F ⊆ extended G F from subset_union_left)
  rw [h.feasible.card_occupied (triangles_triple G)] at ho
  have := h.deterministic_nine
  have := h.feasible.supplement_card
  have hmpos : 0 < M.card := by
    have hfree : 0 < (((extended G F) \ A) \ L).card := by
      have := card_le_card_sdiff_add_card (s := extended G F) (t := A)
      have := card_le_card_sdiff_add_card (s := extended G F \ A) (t := L)
      have := h.support_size
      have := h.feasible.card_occupied (triangles_triple G)
      omega
    obtain ⟨e, he⟩ := card_pos.mp hfree
    obtain ⟨v, hv, _⟩ := hmax e he
    have hh := card_pos.mpr (show (Cut.endpoints M).Nonempty from ⟨v,hv⟩)
    have := Cut.endpoints_card M
    omega
  refine ⟨M.card, hmpos, by omega, ?_⟩
  have he : 3 * coveringNumber G + 2 * M.card ≤ 7 * F.card + 2 * M.card^2 := by omega
  have hd : 3 * coveringNumber G + M.card + F.card ≤ 9 * packingNumber G := by omega
  omega

private theorem matching_arithmetic {t n m : ℕ} (hm : 0 < m)
    (h₁ : 20 * t + 7 * m ≤ 54 * n) (h₂ : 24 * t + 9 * m ≤ 63 * n + 2 * m^2) :
    10 * (t : ℝ) + 3 * Real.sqrt n ≤ 27 * (n : ℝ) := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  by_cases hsmall : m ≤ 3
  · have hb : 8 * t + 3 ≤ 21 * n := by
      rcases show m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl | rfl | rfl <;>
        norm_num at h₂ <;> omega
    have hb' : 8 * (t : ℝ) + 3 ≤ 21 * (n : ℝ) := by exact_mod_cast hb
    linarith only [hs, hb', sq_nonneg (Real.sqrt (n : ℝ) - 2)]
  have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
  have h₁' : 20 * (t : ℝ) + 7 * m ≤ 54 * (n : ℝ) := by exact_mod_cast h₁
  have h₂' : 24 * (t : ℝ) + 9 * m ≤ 63 * (n : ℝ) + 2 * (m : ℝ)^2 := by exact_mod_cast h₂
  by_cases hlarge : 6 * Real.sqrt n ≤ 7 * (m : ℝ)
  · linarith only [hlarge, h₁']
  have he : 0 ≤ (6 * Real.sqrt n - 7 * (m : ℝ)) *
      (2 * (6 * Real.sqrt n + 7 * m) - 63) :=
    mul_nonneg (by linarith only [hlarge]) (by linarith only [hlarge, hm'])
  linarith only [hs, he, h₂', Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

/-- A stronger unconditional square-root improvement from the two cuts. -/
theorem bound27_matching_root (G : SimpleGraph V) :
    10 * (coveringNumber G : ℝ) + 3 * Real.sqrt (packingNumber G) ≤
      27 * (packingNumber G : ℝ) := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨_,h⟩ := exists_optimal (triangles G)
    obtain ⟨m, hm, h₁, h₂⟩ := h.two_matching_cuts hn
    exact matching_arithmetic hm h₁ h₂
  · have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega, show coveringNumber G = 0 by omega]

/-- Sum the square-root savings over the triangle components. -/
theorem bound27_component_root (G : SimpleGraph V) :
    10 * (coveringNumber G : ℝ) +
        3 * (∑ J ∈ Components.parts (triangles G), Real.sqrt (nu J)) ≤
      27 * (packingNumber G : ℝ) := by
  have d := Components.decomposition (triangles G)
  unfold coveringNumber packingNumber
  rw [d.tau_sum (triangles_triple G), d.nu_sum (triangles_triple G),
    Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro J hj
  simpa only [coveringNumber, packingNumber, component_triangles hj] using
    bound27_matching_root (Components.graphOf J)

/-- Every nonempty component saves at least three units. -/
theorem bound27_components (G : SimpleGraph V) :
    10 * coveringNumber G + 3 * kappa G ≤ 27 * packingNumber G := by
  have hk : (kappa G : ℝ) ≤
      ∑ J ∈ Components.parts (triangles G), Real.sqrt (nu J) := by
    calc
      _ = ∑ _J ∈ Components.parts (triangles G), (1 : ℝ) := by simp [kappa]
      _ ≤ _ := by
        apply sum_le_sum
        intro J hj
        obtain ⟨t, ht⟩ := (Components.decomposition (triangles G)).nonempty J hj
        have hp : IsPacking J {t} := by simp [IsPacking, ht]
        have hn : 1 ≤ nu J := by simpa using hp.card_le
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ nu J by exact_mod_cast hn)
  have h : 10 * (coveringNumber G : ℝ) + 3 * kappa G ≤ 27 * (packingNumber G : ℝ) :=
    by linarith only [hk, bound27_component_root G]
  exact_mod_cast h

end Tuza

import Tuza.MatchingBlocks
import Tuza.Seven

/-!
# A square-root term with coefficient one in the 8/3 bound

Purchases in the basic coloring consist of a fixed part and an ordinary
noncrossing list. Controlling the number of edges in the latter by the
two matching arguments gives a quadratic inequality for the saving.
-/

namespace Tuza
open Finset Sym2 Components

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {A O L R : Finset (Sym2 V)}

/-- Pay the relevant crossing corrections in advance. They are already
paid on noncrossing, and no crossing correction outside `O` is needed. -/
theorem Cut.Pattern.simple (h : Cut.Pattern G O A L R) (ha : A ⊆ O) :
    ∃ P S, Cut.SimplePlan G P S ∧ P.card ≤ A.card + L.card ∧
      2 * P.card + S.card ≤ O.card + A.card + L.card + R.card := by
  let P := A ∪ (L ∩ O)
  let S := Cut.prune G ((O ∪ R) \ P)
  have hp : P ⊆ O := union_subset ha inter_subset_right
  have hc : P.card ≤ A.card + L.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card inter_subset_left) _)
  have hd : S ⊆ (O ∪ R) \ P := fun _ he => (Cut.mem_prune.mp he).1
  refine ⟨P,S,⟨fun _ he => (Cut.mem_prune.mp he).2,
    disjoint_left.mpr (fun _ he => (mem_sdiff.mp (hd he)).2), ?_⟩, hc, ?_⟩
  · intro T ht
    by_cases hnd : Disjoint T P
    · right
      have hsub : T ⊆ O ∪ R := by
        rcases h T ht with hat|hto|⟨e,he,f,hf,r,_,heq,hpay⟩
        · exact (hat (hnd.mono_right subset_union_left)).elim
        · exact hto.trans subset_union_left
        · have hr : r ∈ R := by
            rcases hpay with hel|hfl|hr
            · exact (disjoint_left.mp hnd (show e ∈ T by simp [heq])
                (mem_union_right _ (mem_inter.mpr ⟨hel,he⟩))).elim
            · exact (disjoint_left.mp hnd (show f ∈ T by simp [heq])
                (mem_union_right _ (mem_inter.mpr ⟨hfl,hf⟩))).elim
            · exact hr
          rw [heq]
          exact insert_subset (mem_union_left _ he) (insert_subset (mem_union_left _ hf)
            (singleton_subset_iff.mpr (mem_union_right _ hr)))
      exact fun e he => Cut.mem_prune.mpr ⟨mem_sdiff.mpr ⟨hsub he, disjoint_left.mp hnd he⟩,
        triangle_subset_edges G ht he⟩
    · exact .inl hnd
  · have := card_le_card hd
    have := card_sdiff_add_card_eq_card (hp.trans (subset_union_left (s₂ := R)))
    have := card_union_le O R
    omega

theorem IsOptimal.simple_plan (h : IsOptimal (triangles G) F) (hn : 0 < packingNumber G) :
    ∃ A S, Cut.SimplePlan G A S ∧ A.card + (books F).card ≤ 2 * F.card ∧
      2 * A.card + S.card ≤ 5 * F.card + (books F).card := by
  obtain ⟨A,L,R,hpat,hsub,hc⟩ := h.basic_lists hn
  obtain ⟨P,S,hp,hs,hps⟩ := hpat.simple hsub
  have ho := card_le_card (show occupied F ⊆ extended G F from subset_union_left)
  rw [h.feasible.card_occupied (triangles_triple G)] at ho
  exact ⟨P,S,hp,by omega,hps.trans hc⟩

/-- Here `d` is the available cut surplus, measured in half-edge units.
The matching bound on the number of free edges is quadratic in `d`. -/
lemma matching_square {n p a t b s d m k : ℕ} (hp : p ≤ n)
    (hb : b + a ≤ 2*p) (hs : 2*b+s ≤ 5*p+a)
    (hcut : 2*t+m ≤ 2*b+s) (hm : m ≤ d)
    (hsize : s ≤ m^2 + m*d + m) (hd : 3*t + k + d = 8*n) :
    n + 7*(n-p) ≤ d^2 + k := by
  have hlow : 2 * (n + 7*(n-p)) + 3*m ≤ s + 2*d + 2*k := by omega
  have hpoly : m^2 + m*d + 2*d ≤ 2*d^2 + 2*m := by
    by_cases hz : d = 0
    · simp [hz, show m = 0 by omega]
    have hp' : (d : ℤ) ≥ m := by exact_mod_cast hm
    have hd' : (1 : ℤ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hz' : (0 : ℤ) ≤ ((d : ℤ) - m) * (2*d + m - 2) :=
      mul_nonneg (by omega) (by omega)
    have h' : (m : ℤ)^2 + m*d + 2*d ≤ 2*(d : ℤ)^2 + 2*m := by linarith only [hz']
    exact_mod_cast h'
  omega

/-- An exact integer inequality retaining the optimal-family deficit. -/
theorem IsOptimal.eight_square (h : IsOptimal (triangles G) F) :
    packingNumber G + 6 * (packingNumber G - F.card) ≤
      (8 * packingNumber G - (3 * coveringNumber G + (packingNumber G - F.card)))^2 := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨A,S,ha,hb,hs⟩ := h.simple_plan hn
    have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
    have := h.deterministic_seven
    have := h.feasible.supplement_card
    have := h.basic_cut
    let d := 8 * packingNumber G - (3 * coveringNumber G + (packingNumber G - F.card))
    have hde : 3 * coveringNumber G + (packingNumber G - F.card) + d = 8 * packingNumber G :=
      by unfold d; omega
    have hbound : 2*A.card + S.card ≤ 2 * coveringNumber G + d := by omega
    obtain ⟨m,hm,hcut,hsize⟩ := ha.count hbound
    have := matching_square hp hb hs hcut hm hsize hde
    unfold d at this
    omega
  · simp [show packingNumber G = 0 by omega]

/-- Saving `δ + √(ν + 6δ)`, where `δ` is the deficit in the number of
groups of an optimal family. -/
theorem IsOptimal.eight_matching (h : IsOptimal (triangles G) F) :
    3 * (coveringNumber G : ℝ) + ((packingNumber G - F.card : ℕ) : ℝ) +
      Real.sqrt ((packingNumber G : ℝ) + 6 * ((packingNumber G - F.card : ℕ) : ℝ)) ≤
      8 * (packingNumber G : ℝ) := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have hh : 3 * coveringNumber G + (packingNumber G - F.card) ≤ 8 * packingNumber G := by
    have := h.deterministic_seven
    have := h.feasible.supplement_card
    have := h.basic_cut
    omega
  have hb := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr h.eight_square)
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_sub hh] at hb
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
  linarith only [hb]

/-- The 8/3 bound with coefficient one in front of the square root. -/
theorem eight_matching_root (G : SimpleGraph V) :
    3 * (coveringNumber G : ℝ) + Real.sqrt (packingNumber G) ≤
      8 * (packingNumber G : ℝ) := by
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  have ht : 0 ≤ ((packingNumber G - F.card : ℕ) : ℝ) := Nat.cast_nonneg _
  exact (add_le_add (le_add_of_nonneg_right ht)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))).trans h.eight_matching

/-- Apply the refined estimate to each component separately. -/
theorem eight_matching_components (G : SimpleGraph V) :
    3 * (coveringNumber G : ℝ) + (deficit (triangles G) : ℝ) +
      (∑ J ∈ parts (triangles G), Real.sqrt ((nu J : ℝ) + 6 * deficit J)) ≤
      8 * (packingNumber G : ℝ) := by
  have d := decomposition (triangles G)
  have h3 := triangles_triple G
  unfold coveringNumber packingNumber
  rw [d.tau_sum h3, d.deficit_sum h3, d.nu_sum h3, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro J hj
  obtain ⟨B,h⟩ := exists_optimal (triangles (graphOf J))
  have hbound := h.eight_matching
  have he := component_triangles hj
  unfold coveringNumber packingNumber at hbound
  rw [he] at hbound h
  rw [deficit_eq h]
  exact hbound

theorem eight_component_root (G : SimpleGraph V) :
    3 * (coveringNumber G : ℝ) + (deficit (triangles G) : ℝ) +
      (∑ J ∈ parts (triangles G), Real.sqrt (nu J)) ≤ 8 * (packingNumber G : ℝ) := by
  refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) (eight_matching_components G)
  exact fun _ _ => Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- A packing of size at most two already has a cover at most twice as large. -/
theorem sharp_two (hn : packingNumber G ≤ 2) : coveringNumber G ≤ 2 * packingNumber G := by
  by_cases hs : packingNumber G ≤ 1
  · exact exact_small G hs
  have he : packingNumber G = 2 := by omega
  have hr := eight_matching_root G
  rw [he] at hr
  have hsq : 1 < Real.sqrt ((2 : ℕ) : ℝ) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  norm_num only [Nat.cast_ofNat] at hr hsq
  have ht : (coveringNumber G : ℝ) < 5 := by linarith only [hr, hsq]
  have : coveringNumber G < 5 := by exact_mod_cast ht
  omega

/-- The sharp estimate holds for arbitrarily many components, each of
which has maximum packing size at most two. -/
theorem sharp_two_components (hs : ∀ J ∈ parts (triangles G), nu J ≤ 2) :
    coveringNumber G ≤ 2 * packingNumber G := by
  have d := decomposition (triangles G)
  unfold coveringNumber packingNumber
  rw [d.tau_sum (triangles_triple G), d.nu_sum (triangles_triple G), mul_sum]
  apply sum_le_sum
  intro J hj
  have hn : packingNumber (graphOf J) ≤ 2 := by
    rw [packingNumber, component_triangles hj]
    exact hs J hj
  simpa only [coveringNumber, packingNumber, component_triangles hj] using sharp_two hn

end Tuza

import Tuza.Six
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Consequences of the deterministic and basic cuts -/
namespace Tuza
open Finset Sym2 Components
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {k : ℕ}

/-- A graph-level reading of Theorem 11.1. Membership in the family being
covered is given entirely by spoke membership and number of books used. -/
theorem IsOptimal.cover_spokes (h : IsOptimal (triangles G) F)
    {B : GroupFamily (Sym2 V)} (hb : B ⊆ books F) :
    ∃ C : Finset (Sym2 V), (C : Set (Sym2 V)) ⊆ G.edgeSet ∧
      C.card ≤ 6 * (packingNumber G - F.card) ∧
      ∀ t ∈ triangles G, t ⊆ occupied B \ core B → (touched B t).card = 3 →
        ∃ e ∈ t, e ∈ C := by
  classical
  have h3 : TripleSystem (residual (triangles G) F B) :=
    fun t ht => triangles_triple G _ (mem_residual.mp ht).1
  obtain ⟨C,hcov,hc⟩ := h3.exists_cover
  refine ⟨C.filter (· ∈ G.edgeSet),fun _ he => (mem_filter.mp he).2,
    (card_filter_le _ _).trans (hc.le.trans (h.residual_six hb)),?_⟩
  intro t ht hs hn
  obtain ⟨e,he,he'⟩ := hcov t ((h.residual_iff (triangles_triple G) hb).mpr ⟨ht,hs,hn⟩)
  exact ⟨e,he,mem_filter.mpr ⟨he',triangle_subset_edges G ht he⟩⟩

theorem IsFeasible.cliqueFree_supplement (h : IsFeasible (triangles G) F) (hk : G.CliqueFree 4) :
    supplement G F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨g,hg,hclose⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  obtain ⟨hgf,hgc⟩ := mem_filter.mp hg
  have hv := h.valid _ hgf
  obtain ⟨K,hcard,hall⟩ := hv.completed hgc hclose
  exact hk K ⟨fun x hx y hy hxy => hv.block_edge hclose (hall x hx y hy hxy),hcard⟩

theorem cliqueFree_bound (hk : G.CliqueFree 4) :
    5 * coveringNumber G + 7 * deficit (triangles G) ≤ 13 * packingNumber G := by
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  rw [deficit_eq h]
  simpa [packingNumber,h.feasible.cliqueFree_supplement hk] using h.basic_six_closings

/-- Keep any integer amount k of the slack available to the basic cut.
This statement is independent of the additional full-cut purchases. -/
theorem IsOptimal.saved_square (h : IsOptimal (triangles G) F)
    (hk : coveringNumber G + 5 * F.card + (books F).card + k ≤ 8 * packingNumber G) :
    packingNumber G + 7 * (packingNumber G - F.card) ≤
      (8 * packingNumber G - (3 * coveringNumber G + k)) ^ 2 + k := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨A,S,ha,hb,hs⟩ := h.simple_plan hn
    have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
    have := h.basic_cut
    let q := 8 * packingNumber G - (3 * coveringNumber G + k)
    have hq : 3 * coveringNumber G + k + q = 8 * packingNumber G := by unfold q; omega
    have hbound : 2*A.card + S.card ≤ 2 * coveringNumber G + q := by omega
    obtain ⟨m,hm,hcut,hsize⟩ := ha.count hbound
    exact matching_square hp hb hs hcut hm hsize hq
  · simp [show packingNumber G = 0 by omega]

theorem IsOptimal.double_deficit (h : IsOptimal (triangles G) F) :
    3 * (coveringNumber G : ℝ) + 2 * ((packingNumber G - F.card : ℕ) : ℝ) +
      Real.sqrt ((packingNumber G : ℝ) + 5 * ((packingNumber G - F.card : ℕ) : ℝ)) ≤
      8 * (packingNumber G : ℝ) := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have := h.deterministic_six
  have := h.feasible.supplement_card
  have := h.basic_cut
  have hq : 3 * coveringNumber G + 2 * (packingNumber G - F.card) ≤ 8 * packingNumber G :=
    by omega
  have hs : packingNumber G + 5 * (packingNumber G - F.card) ≤
      (8 * packingNumber G - (3 * coveringNumber G + 2 * (packingNumber G - F.card))) ^ 2 := by
    have := h.saved_square (k := 2 * (packingNumber G - F.card)) (by omega)
    omega
  have hb := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hs)
  rw [Nat.cast_pow,Real.sqrt_sq (by positivity),Nat.cast_sub hq] at hb
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb
  linarith only [hb]

/-- Strong unconditional comparison for all finite simple graphs. -/
theorem component_bound (G : SimpleGraph V) :
    3 * (coveringNumber G : ℝ) + 2 * (deficit (triangles G) : ℝ) +
      (∑ J ∈ parts (triangles G), Real.sqrt ((nu J : ℝ) + 5 * deficit J)) ≤
      8 * (packingNumber G : ℝ) := by
  have d := decomposition (triangles G)
  have h3 := triangles_triple G
  unfold coveringNumber packingNumber
  rw [d.tau_sum h3,d.deficit_sum h3,d.nu_sum h3,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro J hj
  obtain ⟨B,h⟩ := exists_optimal (triangles (graphOf J))
  have hbound := h.double_deficit
  have he := component_triangles hj
  unfold coveringNumber packingNumber at hbound
  rw [he] at hbound h
  rw [deficit_eq h]
  exact hbound

end Tuza

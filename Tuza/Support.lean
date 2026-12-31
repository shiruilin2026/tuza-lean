import Tuza.Graph
import Tuza.Books
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimum vertex sets meeting the support (§23)

The support is the union of the original groups, so an edge with both ends
in the chosen vertex set is counted only once. All estimates apply to every
optimum, including any obtained by score-preserving normalization.
-/

namespace Tuza
open Finset

variable {V : Type*} [DecidableEq V]

/-- Edges of the original support incident with the vertex set `X`. -/
def incidentSupport (F : GroupFamily (Sym2 V)) (X : Finset V) : Finset (Sym2 V) :=
  (occupied F).filter fun e => ∃ v ∈ X, v ∈ e

variable [Fintype V] {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {X : Finset V}

/-- The parameter r in the degree-dependent saving. Its defining minimum
is attained whenever the family is optimal. -/
noncomputable def supportRadius (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset V, X.card = k ∧ packingNumber G ≤ 4 * (incidentSupport F X).card}

theorem supportRadius_le (hx : packingNumber G ≤ 4 * (incidentSupport F X).card) :
    supportRadius G F ≤ X.card :=
  Nat.sInf_le (s := {k : ℕ | ∃ Y : Finset V, Y.card = k ∧
    packingNumber G ≤ 4 * (incidentSupport F Y).card}) ⟨X, rfl, hx⟩

theorem incidentSupport_small (hx : X.card < supportRadius G F) :
    4 * (incidentSupport F X).card < packingNumber G :=
  lt_of_not_ge (fun h => not_le.mpr hx (supportRadius_le h))

theorem IsOptimal.support_size (h : IsOptimal (triangles G) F) :
    3 * packingNumber G + (books F).card ≤ (occupied F).card := by
  rw [h.feasible.card_occupied (triangles_triple G), packingNumber]
  have hs := h.three_nu_le_score
  unfold score at hs
  omega

/-- Choose one endpoint from each of ⌈n/4⌉ distinct support edges. -/
theorem IsOptimal.small_vertex_set (h : IsOptimal (triangles G) F) :
    ∃ X : Finset V, X.card ≤ (packingNumber G + 3) / 4 ∧
      packingNumber G ≤ 4 * (incidentSupport F X).card := by
  have hl := h.support_size
  have hk : (packingNumber G + 3) / 4 ≤ (occupied F).card := by omega
  obtain ⟨S, hs, hk⟩ := exists_subset_card_eq hk
  let X := S.image fun e => e.out.1
  have hsub : S ⊆ incidentSupport F X := by
    intro e he
    exact mem_filter.mpr ⟨hs he, e.out.1, mem_image_of_mem _ he, Sym2.out_fst_mem e⟩
  exact ⟨X, card_image_le.trans hk.le, by have := card_le_card hsub; omega⟩

theorem IsOptimal.exists_supportRadius (h : IsOptimal (triangles G) F) :
    ∃ X : Finset V, X.card = supportRadius G F ∧
      packingNumber G ≤ 4 * (incidentSupport F X).card := by
  obtain ⟨X, _, hx⟩ := h.small_vertex_set
  exact Nat.sInf_mem (s := {k : ℕ | ∃ Y : Finset V, Y.card = k ∧
    packingNumber G ≤ 4 * (incidentSupport F Y).card}) ⟨X.card, X, rfl, hx⟩

/-- For n positive, 1 ≤ r ≤ ⌈n/4⌉ ≤ n. -/
theorem IsOptimal.supportRadius_bounds (h : IsOptimal (triangles G) F)
    (hn : 0 < packingNumber G) :
    1 ≤ supportRadius G F ∧ supportRadius G F ≤ (packingNumber G + 3) / 4 ∧
      (packingNumber G + 3) / 4 ≤ packingNumber G := by
  obtain ⟨X, hx, hb⟩ := h.small_vertex_set
  refine ⟨?_, (supportRadius_le hb).trans hx, by omega⟩
  obtain ⟨Y, hy, hi⟩ := h.exists_supportRadius
  rw [← hy]
  by_contra! hlt
  have h0 : Y = ∅ := card_eq_zero.mp (by omega)
  simp [h0, incidentSupport] at hi
  omega

theorem IsFeasible.occupied_edges (h : IsFeasible (triangles G) F) :
    (occupied F : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨g, hg, heg⟩ := mem_biUnion.mp (show e ∈ occupied F from he)
  obtain ⟨t, ht, het⟩ := mem_biUnion.mp (show e ∈ support g from heg)
  exact triangle_subset_edges G ((h.valid g hg).subset ht) het

/-- Multiple incidences at an edge only help this upper bound. -/
theorem IsFeasible.incidentSupport_le [DecidableRel G.Adj]
    (h : IsFeasible (triangles G) F) (X : Finset V) :
    (incidentSupport F X).card ≤ X.card * G.maxDegree := by
  have hs : incidentSupport F X ⊆ X.biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    obtain ⟨he, v, hv, hve⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨v, hv, SimpleGraph.mem_incidenceFinset.mpr ⟨h.occupied_edges he, hve⟩⟩
  calc
    _ ≤ (X.biUnion (fun v => G.incidenceFinset v)).card := card_le_card hs
    _ ≤ ∑ v ∈ X, (G.incidenceFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ X, G.maxDegree := sum_le_sum fun v _ => by
      rw [G.card_incidenceFinset_eq_degree]
      exact G.degree_le_maxDegree v
    _ = _ := by simp

theorem IsOptimal.packing_le_degree [DecidableRel G.Adj] (h : IsOptimal (triangles G) F) :
    packingNumber G ≤ 4 * supportRadius G F * G.maxDegree := by
  obtain ⟨X, hx, hi⟩ := h.exists_supportRadius
  rw [← hx, Nat.mul_assoc]
  exact hi.trans (Nat.mul_le_mul_left 4 (h.feasible.incidentSupport_le X))

/-- When the vertex bits agree outside a set of fewer than r vertices,
buying all the support edges there leaves at least n/4 above the cover
number, under the comparison bound. -/
theorem IsOptimal.agreement_outside (h : IsOptimal (triangles G) F)
    {X : Finset V} {B : Finset (Sym2 V)} (hx : X.card < supportRadius G F)
    (ht : 20 * coveringNumber G ≤ 49 * packingNumber G)
    (hB : ∀ e ∈ occupied F, (∀ v ∈ e, v ∉ X) → e ∈ B) :
    packingNumber G + 4 * coveringNumber G ≤ 4 * B.card := by
  have hs : occupied F \ incidentSupport F X ⊆ B := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    exact hB e he fun v hv hX => hn (mem_filter.mpr ⟨he, v, hX, hv⟩)
  have hc := card_le_card hs
  have hi := incidentSupport_small hx
  have hd := card_sdiff_add_card_eq_card
    (show incidentSupport F X ⊆ occupied F from filter_subset _ _)
  have ho := h.support_size
  omega

end Tuza

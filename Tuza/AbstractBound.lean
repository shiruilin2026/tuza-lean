import Tuza.GraphTheorem

/-! # The bound in the abstract

The first form uses the paper's parameters. The second spells out both
extremal problems and their solutions entirely in standard graph and set
notation. The same positive number works for every graph. -/
namespace Tuza
open Finset Sym2
open scoped Classical
universe u

theorem abstract_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type u) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
        20 * (coveringNumber G : ℝ) ≤
          49 * (packingNumber G : ℝ) - c * Real.sqrt (packingNumber G) := by
  refine ⟨9 * eta 21, Manuscript.constants.1, ?_⟩
  intro V _ _ G
  have hd : 0 ≤ (Components.deficit (triangles G) : ℝ) := Nat.cast_nonneg _
  linarith only [Manuscript.theorem23_3 G, hd]

/-- An optimal packing P and an optimal cover C, with no project-defined
predicate in the statement. Each member of P is its own three-edge set. -/
theorem graph_bound_with_saving :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        ∃ (P : Finset (Finset (Sym2 V))) (C : Finset (Sym2 V)),
        (∀ T ∈ P, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
          T = {s(x,y), s(y,z), s(z,x)}) ∧
        (∀ T ∈ P, ∀ U ∈ P, T ≠ U → Disjoint T U) ∧
        (∀ Q : Finset (Finset (Sym2 V)),
          (∀ T ∈ Q, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
            T = {s(x,y), s(y,z), s(z,x)}) →
          (∀ T ∈ Q, ∀ U ∈ Q, T ≠ U → Disjoint T U) → Q.card ≤ P.card) ∧
        (∀ e ∈ C, e ∈ G.edgeSet) ∧
        (∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x →
          s(x,y) ∈ C ∨ s(y,z) ∈ C ∨ s(z,x) ∈ C) ∧
        (∀ D : Finset (Sym2 V), (∀ e ∈ D, e ∈ G.edgeSet) →
          (∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x →
            s(x,y) ∈ D ∨ s(y,z) ∈ D ∨ s(z,x) ∈ D) → C.card ≤ D.card) ∧
        20 * (C.card : ℝ) ≤ 49 * (P.card : ℝ) - c * Real.sqrt P.card := by
  obtain ⟨c,hc,h⟩ := abstract_bound.{u}
  refine ⟨c,hc,?_⟩
  intro V _ G
  let := Fintype.ofFinite V
  obtain ⟨P,hP,hmax⟩ := exists_packing (triangles G)
  obtain ⟨C,hC,hmin⟩ := (coveringNumber_le_iff G (coveringNumber G)).mp le_rfl
  refine ⟨P,C,fun T hT => (mem_triangles G).mp (hP.1 hT),
    fun _ hT _ hU hn => hP.2 hT hU hn,?_,fun _ he => hC.1 he,hC.2,?_,?_⟩
  · intro Q ht hq
    have hp : IsPacking (triangles G) Q :=
      ⟨fun T hm => (mem_triangles G).mpr (ht T hm),fun _ hT _ hU => hq _ hT _ hU⟩
    exact hp.card_le.trans hmax.ge
  · intro D _ hd
    exact hmin.trans ((isCover_iff G D).mpr hd).tau_le
  rw [hmax]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmin) (by norm_num : (0:ℝ) ≤ 20)).trans (h V G)

end Tuza

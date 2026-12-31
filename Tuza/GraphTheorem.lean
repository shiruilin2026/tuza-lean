import Tuza.Manuscript

/-! # The graph conclusion without any project-defined predicates

This statement only uses a finite vertex type and a simple graph.
Both families are explicit witnesses. A triangle is represented by
its three unordered edges, so the same triangle cannot be packed
twice by choosing another order of its vertices. -/
namespace Tuza
open Finset Sym2
open scoped Classical

theorem triangle_packing_covering {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (P : Finset (Finset (Sym2 V))) (C : Finset (Sym2 V)),
      (∀ T ∈ P, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        T = {s(x,y), s(y,z), s(z,x)}) ∧
      (∀ T ∈ P, ∀ U ∈ P, T ≠ U → Disjoint T U) ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x →
        s(x,y) ∈ C ∨ s(y,z) ∈ C ∨ s(z,x) ∈ C) ∧
      20 * C.card ≤ 49 * P.card := by
  let := Fintype.ofFinite V
  obtain ⟨P,hP,hmax⟩ := exists_packing (triangles G)
  obtain ⟨C,hC,hmin⟩ := (coveringNumber_le_iff G (coveringNumber G)).mp le_rfl
  refine ⟨P,C,fun T hT => (mem_triangles G).mp (hP.1 hT),
    fun _ hT _ hU hn => hP.2 hT hU hn,fun _ he => hC.1 he,hC.2,?_⟩
  rw [hmax]
  exact (Nat.mul_le_mul_left _ hmin).trans (tuza49 G)

end Tuza

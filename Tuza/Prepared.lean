import Tuza.Outside

/-! # Packaging disjoint external witnesses with their partner data -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b c x y z u v : V} {X : Finset V} {e f g r k : Sym2 V}
    {T U : Finset (Sym2 V)}
variable {P Q : Finset (Finset (Sym2 V))} {n : ℕ}

structure Prepared (G : SimpleGraph V) (H D : GroupFamily (Sym2 V))
    (P Q : Finset (Finset (Sym2 V))) (n : ℕ) : Prop where
  pack : IsPacking (triangles G) Q
  size : Q.card = n
  paid : ∀ T ∈ Q, HasPartner (H \ D) T
  clear : Disjoint (P.biUnion id) (Q.biUnion id)

theorem Prepared.empty : Prepared G H D P ∅ 0 :=
  ⟨empty_packing _,rfl,by simp,by simp⟩

theorem Prepared.add (hp : Prepared G H D P Q n) (ht : AtDemand G H D a b u)
    (hP : ∀ T ∈ P, Disjoint (tri a b u) T) (hQ : ∀ T ∈ Q, Disjoint (tri a b u) T) :
    Prepared G H D P (insert (tri a b u) Q) (n+1) := by
  have hn : tri a b u ∉ Q := fun hm =>
    disjoint_left.mp (hQ _ hm) (tip_edge _ _ _) (tip_edge _ _ _)
  refine ⟨hp.pack.insert ht.triangle hQ,by rw [card_insert_of_notMem hn,hp.size],?_,?_⟩
  · intro t h
    rcases mem_insert.mp h with rfl|hm
    · exact ht.partner
    · exact hp.paid _ hm
  · rw [biUnion_insert,disjoint_union_right]
    exact ⟨(disjoint_biUnion_left _ _ _).mpr fun _ hm => (hP _ hm).symm,hp.clear⟩

omit [Fintype V] in
theorem outside_clear (hu : u ∉ X) (hT : ∀ e ∈ T, ∀ v ∈ e, v ∈ X)
    (hne : s(a,b) ∉ T) : Disjoint (tri a b u) T := by
  refine disjoint_left.mpr fun e he het => ?_
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact hne het
  · exact hu (hT _ het _ (by simp))
  · exact hu (hT _ het _ (by simp))

omit [Fintype V] in
theorem outside_separate (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∉ X) (hv : v ∉ X) (hne : s(a,b) ≠ s(x,y))
    (ht : u ≠ v ∨ (a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y)) :
    Disjoint (tri a b u) (tri x y v) := by
  have h₁ : a ≠ v := ne_of_mem_of_not_mem ha hv
  have h₂ : b ≠ v := ne_of_mem_of_not_mem hb hv
  have h₃ : x ≠ u := ne_of_mem_of_not_mem hx hu
  have h₄ : y ≠ u := ne_of_mem_of_not_mem hy hu
  simp only [tri_edges,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    Sym2.eq_iff,ne_eq] at hne ⊢
  grind only

omit [Fintype V] in
theorem on_triangle (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    ∀ e ∈ tri a b c, ∀ v ∈ e, v ∈ X := by
  intro e he v hv
  rcases endpoint_of_tri he hv with rfl|rfl|rfl <;> assumption

omit [Fintype V] in
theorem Within.one (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) : Within {{tri a b c}} X := by
  unfold Within
  rw [occupied_singleton,support_singleton]
  exact on_triangle ha hb hc

omit [Fintype V] in
theorem Within.add (hw : Within D X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    Within (insert {tri a b c} D) X := by
  intro e he
  rw [occupied,biUnion_insert,support_singleton] at he
  exact (mem_union.mp he).elim (on_triangle ha hb hc e) (hw e)

end Tuza

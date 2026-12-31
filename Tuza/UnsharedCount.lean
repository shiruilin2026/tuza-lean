import Tuza.UnsharedRoutes

/-! # Counting regular partners from their possible unused edges (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

/-- A bound on the number of distinct witnesses of a predicate. -/
def Limited {ι : Type*} (n : ℕ) (P : ι → Prop) :=
  ∀ D : Finset ι, (∀ i ∈ D, P i) → D.card ≤ n

namespace Limited
variable {ι : Type*} {P Q R : ι → Prop} {n m : ℕ}

theorem one (hu : ∀ i j, P i → P j → i = j) : Limited 1 P :=
  fun _ h => card_le_one.mpr fun i hi j hj => hu _ _ (h i hi) (h j hj)

theorem two (ha : Limited n P) (hb : Limited m Q) :
    Limited (n + m) fun i => P i ∨ Q i := by
  classical
  intro D hD
  rw [← card_filter_add_card_filter_not P]
  exact Nat.add_le_add (ha _ fun _ hi => (mem_filter.mp hi).2) (hb _ fun i hi =>
    (hD i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)

theorem sub (ha : Limited n P) (hs : ∀ i, Q i → P i) : Limited n Q :=
  fun D h => ha D fun i hi => hs i (h i hi)

theorem weaken (ha : Limited n P) (hn : n ≤ m) : Limited m P :=
  fun D h => (ha D h).trans hn

theorem duplicate (ha : ¬ Limited 1 P) : ∃ T X, P T ∧ P X ∧ T ≠ X := by
  by_contra! H
  exact ha (one H)

theorem edge (hf : IsFeasible (triangles G) F) (a : Sym2 V) :
    Limited 1 fun T => {T} ∈ F ∧ a ∈ T :=
  one fun _ _ A B => singleton_injective (hf.owner A.1 B.1 (by simpa using A.2 : a ∈ _)
    (by simpa using B.2))

end Limited

theorem ViaSpokes.limit (hf : IsFeasible (triangles G) F) :
    Limited 1 fun T => C.ViaSpokes S f r T p q :=
  Limited.one fun _ _ A B => A.unique hf B

theorem ViaPage.limit (hf : IsFeasible (triangles G) F) :
    Limited 2 fun T => C.ViaPage S f r T p α β δ :=
  (ViaSpokes.limit hf).two (ViaSpokes.limit hf)

theorem ViaPage.one_if_supplement (hf : IsFeasible (triangles G) F)
    (hs : s(α, δ) ∈ supplement G F ∨ s(β, δ) ∈ supplement G F) :
    Limited 1 fun T => C.ViaPage S f r T p α β δ := by
  rcases hs with hs|hs
  · exact (ViaSpokes.limit (q := s(β, δ)) hf).sub fun _ H =>
      H.resolve_left (fun W => W.no_supp hs)
  exact (ViaSpokes.limit (q := s(α, δ)) hf).sub fun _ H =>
    H.resolve_right (fun W => W.no_supp hs)

namespace SeparatePage
variable (P : SeparatePage i α β δ) (hf : IsFeasible (triangles G) F)
include P hf

theorem one_off_tip (hp : p ∈ support i) (hδ : δ ∉ p) :
    Limited 1 fun T => C.ViaPage S f r T p α β δ :=
  Limited.one fun _ _ A B => by_contra fun hn => hδ (P.repeat_tip hp hf A B hn)

/-- If the two opposite pages meet at a common tip, four pairs
of spokes give at most three singles. A single containing wα must
also contain y w or z α. The same reasoning applies to wβ. -/
theorem grid (hz : s(z, δ) ∈ support i) (hwy : w ≠ y) :
    Limited 3 fun T =>
      C.ViaPage S s(y, z) r T s(z, δ) α β δ ∨ C.ViaPage S s(y, z) r T s(w, δ) α β δ := by
  have hza : z ≠ α := fun h => P.left (h ▸ hz)
  have hzb : z ≠ β := fun h => P.right (h ▸ hz)
  have cover {T} {c : V} (H : C.ViaSpokes S s(y, z) r T s(w, δ) s(c, δ)) (hn : z ≠ c) :
      s(z, c) ∈ T ∨ s(y, w) ∈ T := by
    have hw := H.forces
    obtain ⟨_, _, _, _, W, _⟩ := H
    have ht := (hf.valid _ W.second).subset (mem_singleton_self _)
    obtain ⟨v, hv, hb⟩ := common_vertex_in_triangle W.triad (by simp : s(y, z) ∈ _)
      (show _ ∈ _ from mem_insert_of_mem (mem_insert_self _ _))
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact .inr (triangle_ends ht W.right hw hb (by simp) hwy.symm)
    exact .inl (triangle_ends ht W.right hw hb (by simp) hn)
  refine ((Limited.edge hf s(z, α)).two ((Limited.edge hf s(z, β)).two
    (Limited.edge hf s(y, w)))).sub ?_
  rintro T ((H|H)|(H|H))
  · exact .inl ⟨H.single, H.forces⟩
  · exact .inr (.inl ⟨H.single, H.forces⟩)
  · exact (cover H hza).imp (fun h => ⟨H.single, h⟩) (fun h => .inr ⟨H.single, h⟩)
  exact .inr ((cover H hzb).imp (fun h => ⟨H.single, h⟩) (fun h => ⟨H.single, h⟩))

end SeparatePage
end Tuza.ColorPlan

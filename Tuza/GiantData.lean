import Tuza.OppositeGeometry

/-! # The local data used at a member of the priority class U' (§9.1)

Here f is the priority demand, g has the unique basic spoke contact
{g,w,r} in book P, and m has an empty basic list. The bounds on the
long list and number of added contacts are unnecessary locally.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Finset (Sym2 V)}
    {f g m w r : Sym2 V} {P : PageGroup (Sym2 V)}

structure Giant (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g m w r : Sym2 V)
    (P : PageGroup (Sym2 V)) : Prop where
  single : {S} ∈ F
  face : S = {f,g,m}
  book : P ∈ books (F \ C.B)
  spoke : w ∈ support P
  off : w ∉ core (F \ C.B)
  outer : r ∉ extended G F
  triangle : {g,w,r} ∈ triangles G
  unique : ∀ k, C.BasicKey g k → k = r
  empty : ∀ k, ¬ C.BasicKey m k
  added : (∃ k, C.BaseKey g k) ∨ C.BaseKey m r
  shares : ∀ k, C.BaseKey m k → k = r

namespace Giant
variable (A : C.Giant S f g m w r P)
include A

theorem first : f ∈ S := by simp [A.face]
theorem second : g ∈ S := by simp [A.face]
theorem last : m ∈ S := by simp [A.face]

theorem ordinary : C.OrdinarySpoke w := ⟨_,A.book,A.spoke,A.off⟩
theorem basic : C.BasicKey g r := ⟨A.outer,w,A.ordinary.nonbase,A.triangle⟩
theorem tag : C.Tag r r := .inl ⟨A.outer,rfl⟩

theorem distinct (h : IsFeasible (triangles G) F) : f ≠ g ∧ f ≠ m ∧ g ≠ m := by
  have hc := triangles_triple G _ ((h.valid _ A.single).subset (mem_singleton_self S))
  rw [A.face] at hc
  have hfg := card_le_two (a := f) (b := g)
  have hgm := card_le_two (a := g) (b := m)
  have hfm := card_le_two (a := f) (b := m)
  refine ⟨?_,?_,?_⟩
  · rintro rfl; rw [insert_idem] at hc; omega
  · rintro rfl; rw [insert_comm,insert_eq_of_mem (mem_singleton_self _)] at hc; omega
  · rintro rfl; rw [insert_eq_of_mem (mem_singleton_self _)] at hc; omega

end Giant
end Tuza.ColorPlan

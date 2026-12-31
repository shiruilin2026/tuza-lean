import Tuza.WeakThree

/-! # Ordering the basic demands and identifying the wide cases (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def basicSize (C : ColorPlan G F) (e : Sym2 V) := (C.basicTriangles e).card

def Weak (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop :=
  {S} ∈ F ∧ (∀ e ∈ S, ¬C.UnusedChoice e) ∧ ∀ e r, ¬C.FanWitness S e r

structure OrderedLists (C : ColorPlan G F) (a x y : V) : Prop where
  weak : C.Weak (tri a x y)
  long : C.basicSize s(a,x) ≤ C.basicSize s(x,y)
  short : C.basicSize s(a,y) ≤ C.basicSize s(a,x)

theorem order_triangle (n : Sym2 V → ℕ) (a x y : V) :
    ∃ b v w, tri a x y = tri b v w ∧ n s(b,v) ≤ n s(v,w) ∧ n s(b,w) ≤ n s(b,v) := by
  by_cases h₁ : n s(a,x) ≤ n s(x,y)
  · by_cases h₂ : n s(a,y) ≤ n s(a,x)
    · exact ⟨a,x,y,rfl,h₁,h₂⟩
    by_cases h₃ : n s(a,y) ≤ n s(x,y)
    · exact ⟨a,y,x,tri_swap_last _ _ _,by rw [Sym2.eq_swap (a := y)]; exact h₃,by omega⟩
    exact ⟨x,y,a,tri_rotate _ _ _,by rw [Sym2.eq_swap (a := y)]; omega,
      by rw [Sym2.eq_swap (a := x) (b := a)]; omega⟩
  by_cases h₂ : n s(a,y) ≤ n s(a,x)
  · by_cases h₃ : n s(a,y) ≤ n s(x,y)
    · exact ⟨y,x,a,by rw [tri_swap,tri_rotate,tri_rotate],by
        rw [Sym2.eq_swap (a := y),Sym2.eq_swap (a := x) (b := a)]; omega,by
        rw [Sym2.eq_swap (a := y) (b := a),Sym2.eq_swap (a := y) (b := x)]; omega⟩
    exact ⟨y,a,x,by rw [← tri_rotate],by rw [Sym2.eq_swap (a := y)]; omega,by
      rw [Sym2.eq_swap (a := y) (b := x),Sym2.eq_swap (a := y) (b := a)]; omega⟩
  exact ⟨x,a,y,tri_swap _ _ _,by rw [Sym2.eq_swap (a := x)]; omega,
    by rw [Sym2.eq_swap (a := x) (b := a)]; omega⟩

include h in
theorem Weak.ordered (W : C.Weak S) : ∃ a x y, S = tri a x y ∧ C.OrderedLists a x y := by
  obtain ⟨a,x,y,_,_,_,rfl⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ W.1).subset (mem_singleton_self _))
  obtain ⟨b,v,w,he,h₁,h₂⟩ := order_triangle C.basicSize a x y
  exact ⟨_,_,_,he,he ▸ W,h₁,h₂⟩

theorem basicKey_positive (hpos : 1 ≤ C.basicSize e) : ∃ k, C.BasicKey e k := by
  obtain ⟨_,ht⟩ := card_pos.mp hpos
  obtain ⟨ht,f,hf,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact ⟨r,hr,f,hf,ht⟩

namespace OrderedLists
variable (D : C.OrderedLists a x y)
include D

theorem single : {tri a x y} ∈ F := D.weak.1

theorem not_strong : ¬ C.StrongLengths a y x := by
  intro H
  exact D.weak.2.1 _ (tip_edge a x y)
    ⟨a,y,x,rfl,by rw [tri_swap_last]; exact D.single,H⟩

theorem big_pair (hf : 2 ≤ C.basicSize s(a,x)) :
    C.basicSize s(a,x) = 2 ∧ C.basicSize s(x,y) = 2 ∧
    ¬C.PassesExceptions a y x := by
  have hl := le_trans hf D.long
  rw [Sym2.eq_swap (a := x) (b := y)] at hl
  have hn : ¬C.PassesExceptions a y x :=
    fun hh => D.not_strong (.inl ⟨hl,.inl ⟨hf,hh⟩⟩)
  have ht := hn
  unfold PassesExceptions at ht
  push Not at ht
  have he := ht.2.1
  rw [Sym2.eq_swap] at he
  exact ⟨ht.1,he,hn⟩

include h

theorem three (he : 2 ≤ C.basicSize s(x,y)) (hg : 1 ≤ C.basicSize s(a,y)) :
    ∃ k l, C.ThreeLists (tri a x y) s(x,y) s(a,x) s(a,y) k l := by
  obtain ⟨k,hk⟩ := basicKey_positive (hg.trans D.short)
  obtain ⟨l,hl⟩ := basicKey_positive hg
  have hn := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  refine ⟨_,_,D.single,by simp [tri],by simp [tri],tip_edge _ _ _,?_,?_,?_,
    C.two_basic D.single (by simp [tri]) he,hk,hl⟩ <;>
    rw [ne_eq,Sym2.eq_iff] <;> grind only

end OrderedLists
end
end Tuza.ColorPlan

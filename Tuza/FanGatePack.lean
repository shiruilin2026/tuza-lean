import Tuza.FanChoiceTrade

/-! # Packing the common contact, base contact and choice at a fan (§10.2) -/

namespace Tuza.ColorPlan.FanGate
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {u v x w y p z : V} {i j : PageGroup (Sym2 V)} {f g s t q d : Sym2 V}
  (J : C.FanGate u v x w y) (R : C.OrdinaryChoice v x p i j)
  (L : C.GuardArm (tri u w y) s(u,w) s(v,w) f g t q d) (h : IsFeasible (triangles G) F)

include J R L h

theorem pack (hsep : Disjoint {s(u,v),s(u,w),s(v,w)} ({f,g,t} : Finset _)) :
    IsPacking (triangles G) {tri v x p,{s(u,v),s(u,w),s(v,w)},{f,g,t}} ∧
    ({tri v x p,{s(u,v),s(u,w),s(v,w)},{f,g,t}} : Finset (Finset (Sym2 V))).card = 3 := by
  have hn := J.distinct h
  simp at hn
  have hvx : s(v,x) ∈ tri u v x := by simp [tri]
  have hs := C.single_ordinary J.single
  have ho := C.single_ordinary J.other
  have hvo := IsFeasible.single_sub hs hvx
  have hvp := support_subset_occupied (mem_filter.mp R.left).1 R.first
  have hxp := support_subset_occupied (mem_filter.mp R.right).1 R.second
  have hreg {e} (he : e ∈ tri v x p) (hc : e ∈ core (F \ C.B)) : e = s(v,x) := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
    have := R.first_spoke
    have := R.second_spoke
    grind only
  have hrv : s(v,w) ∉ occupied (F \ C.B) := C.tag_out h J.tag
  have ht := C.tag_out h L.tag
  have occupiedR {e} (he : e ∈ tri v x p) : e ∈ occupied (F \ C.B) := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
    grind only
  have fromT {e} (he : e ∈ tri u w y) (hm : e ∈ tri v x p) : False :=
    disjoint_right.mp (J.sep h) he ((hreg hm
      (mem_biUnion.mpr ⟨_,ho,by simpa using he⟩)).symm ▸ hvx)
  refine three_disjoint R.triangle J.triad L.triad ?_ ?_ hsep
  · refine disjoint_right.mpr fun e he hek => ?_
    rw [mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · have heq := hreg hek (mem_biUnion.mpr ⟨_,hs,by simp [tri]⟩)
      rw [Sym2.eq_iff] at heq
      grind only
    · exact fromT (by simp [tri]) hek
    exact hrv (occupiedR hek)
  refine disjoint_right.mpr fun e he hek => ?_
  rw [mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact fromT L.demand hek
  · exact (L.source.base_regular h J.single).2 ((hreg hek L.source.base_core).symm ▸ hvx)
  exact ht (occupiedR hek)

theorem witness_disjoint (A : C.BasicTipKey u x z s) (hz : z ≠ y)
    (hsq : s ≠ q) :
    Disjoint (tri u x z)
      (tri v x p ∪ ({s(u,v),s(u,w),s(v,w)} ∪ ({f,g,t} : Finset _))) := by
  have hn := J.distinct h
  simp at hn
  have hzo := J.witness_out h R A
  have hpo := J.choice_out h R
  simp at hzo hpo
  have hz' : z ∉ ({u,v,x,w,y} : Finset V) := by simp; grind only
  have hz'' : z ∉ ({u,v,x} : Finset V) := by simp; grind only
  have hp' : p ∉ ({u,v,x} : Finset V) := by simp; grind only
  refine disjoint_union_right.mpr ⟨outside_separate (by simp) (by simp) (by simp) (by simp)
    hz'' hp' (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inl (by grind only)),
    disjoint_union_right.mpr ⟨?_,?_⟩⟩
  · rw [← book_sides]
    exact outside_clear hz' (on_triangle (by simp) (by simp) (by simp))
      (by simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hT := outside_clear (a := u) (b := x) (T := tri u w y) hz'
    (on_triangle (by simp) (by simp) (by simp))
    (disjoint_left.mp (J.sep h) (tip_edge _ _ _))
  obtain ⟨b,hb,heq⟩ := A.openTip.edge
  have hto := C.tag_out h L.tag
  have hst := (C.tag_separation h (show C.Tag s s from .inl ⟨A.2.1,rfl⟩) L.tag hsq).1
  have hs := A.2.1
  have hgo := in_old_support (core_subset _ L.source.base_core)
  have hbg : b ≠ g := by
    obtain ⟨I,hI,hgI,_⟩ := L.source
    exact ne_of_mem_of_not_mem (mem_biUnion.mpr ⟨I,C.ordinary hI,hgI⟩) (mem_sdiff.mp hb).2 |>.symm
  have huxo := IsFeasible.single_sub (C.single_ordinary J.single) (tip_edge _ _ _)
  have huxg : s(u,x) ≠ g := fun hh =>
    (L.source.base_regular h J.single).2 (hh ▸ tip_edge _ _ _)
  have hbo := (mem_sdiff.mp hb).1
  have hsg : s ≠ g := fun hh => hs (mem_union_left _ (hh.symm ▸ hgo))
  rw [disjoint_insert_right,disjoint_insert_right,disjoint_singleton_right]
  refine ⟨disjoint_right.mp hT L.demand,?_⟩
  rw [heq]
  simp only [mem_insert,mem_singleton]
  grind only

end Tuza.ColorPlan.FanGate

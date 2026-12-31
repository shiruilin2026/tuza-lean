import Tuza.WeakSort

/-! # The two large lists of a weak single (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def StableList (C : ColorPlan G F) (S : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∀ ⦃T k⦄, C.Incidence S T e k → T ∈ C.basicTriangles e

def SingleListAt (C : ColorPlan G F) (S : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∀ T ∈ C.basicTriangles e, SinglePartner F S T

theorem stable_of_no_extra (hmark : ∀ i, ¬ C.MarkedReserve e i)
    (hb : ¬(C.baseTriangles e).Nonempty) : C.StableList S e := by
  intro T k A
  apply A.from_basic
  rcases C.incidence_key A with ⟨g,hg,r,ht,hr,hT⟩|⟨g,d,r,hg,_,hr,hT⟩
  · rcases ht with ⟨hx,rfl⟩|⟨i,hi,_,hz⟩
    · exact ⟨hx,g,hg,hT⟩
    exact False.elim (hmark i ⟨hi,g,hg,r,by rw [zone,ite_eq_left hi]; exact hz,hr,hT⟩)
  exact False.elim (hb ⟨_,C.mem_baseTriangles.mpr ⟨hT,g,d,r,hg,hr,rfl⟩⟩)

include h
theorem shared_keys (hs : {tri a x y} ∈ F) (he : C.basicTips a x = C.basicTips y x) :
    C.basicKeys s(a,x) = C.basicKeys s(x,y) := by
  have hs' : {tri x a y} ∈ F := by rw [tri_swap]; exact hs
  have flip {a b t k} (H : C.BasicTipKey a b t k) : C.BasicTipKey b a t k :=
    ⟨H.openTip.swap.triangle,H.2.1,H.openTip.swap.edge⟩
  ext k
  rw [C.mem_basicKeys,C.mem_basicKeys]
  constructor
  · intro hh
    obtain ⟨t,H⟩ := hh.tip
    have hy : C.HasBasicTip y x t := (C.mem_basicTips.mp (he ▸ C.mem_basicTips.mpr ⟨_,H⟩))
    obtain ⟨l,Y⟩ := hy
    obtain ⟨rfl,rfl⟩ := (flip H).fan (flip Y) h hs'
    exact (flip Y).basic
  intro hh
  obtain ⟨t,H⟩ := hh.tip
  have ha : C.HasBasicTip a x t := C.mem_basicTips.mp
    (he.symm ▸ C.mem_basicTips.mpr ⟨_,flip H⟩)
  obtain ⟨l,Y⟩ := ha
  obtain ⟨rfl,rfl⟩ := (flip Y).fan H h hs'
  exact Y.basic

theorem shared_keys_single (hs : {S} ∈ F) (he : e ∈ S) (hf : f ∈ S)
    (hn : e ≠ f) (hk : C.basicKeys e = C.basicKeys f)
    (hb : (C.baseTriangles e).Nonempty) : C.SingleListAt S f := by
  obtain ⟨k,hk'⟩ := base_triangles_nonempty hb
  intro T ht
  obtain ⟨ht,g,hg,t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  have ht' : C.BasicKey f t := ⟨ho,g,hg,ht⟩
  have hne : t ≠ k := fun hh => C.basic_not_base h hs he
    (C.mem_basicKeys.mp (hk.symm ▸ C.mem_basicKeys.mpr ht')) (hh.symm ▸ hk')
  obtain ⟨P,hP,hpn,hgP⟩ := C.base_loose_single h hs he hf hn hk' hg
    (a := t) (.inl ⟨ho,rfl⟩) ht hne
  exact ⟨P,hP,hpn,not_disjoint_iff.mpr ⟨_,by simp,hgP⟩⟩

namespace OrderedLists
variable (D : C.OrderedLists a x y)
include D

theorem two_pair (hf : 2 ≤ C.basicSize s(a,x)) :
    (C.StableList (tri a x y) s(a,x) ∧ C.StableList (tri a x y) s(x,y)) ∨
    (C.StableList (tri a x y) s(x,y) ∧ C.SingleListAt (tri a x y) s(x,y)) ∨
    (C.StableList (tri a x y) s(a,x) ∧ C.SingleListAt (tri a x y) s(a,x)) := by
  obtain ⟨h₁,h₂,hn⟩ := D.big_pair hf
  unfold PassesExceptions at hn
  push Not at hn
  rw [Sym2.eq_swap (a := y) (b := x)] at hn
  obtain ⟨_,_,hm,hp,hh⟩ := hn
  have hnd := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  have hne : s(a,x) ≠ s(x,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  by_cases hb : (C.baseTriangles s(a,x)).Nonempty
  · have hEq : C.basicTips a x = C.basicTips y x := by tauto
    have hno : ¬(C.baseTriangles s(x,y)).Nonempty := by rw [(hh (.inl hb)).2 hb]; simp
    exact .inr (.inl ⟨stable_of_no_extra hp hno,shared_keys_single h D.single (by simp [tri])
      (by simp [tri]) hne (shared_keys h D.single hEq) hb⟩)
  have hst : C.StableList (tri a x y) s(a,x) := stable_of_no_extra hm hb
  by_cases hb' : (C.baseTriangles s(x,y)).Nonempty
  · have hEq : C.basicTips a x = C.basicTips y x := by tauto
    exact .inr (.inr ⟨hst,shared_keys_single h D.single (by simp [tri]) (by simp [tri])
      hne.symm (shared_keys h D.single hEq).symm hb'⟩)
  exact .inl ⟨hst,stable_of_no_extra hp hb'⟩

include hi in
theorem empty_full (hf : 2 ≤ C.basicSize s(a,x)) : ¬∃ T k, C.Incidence (tri a x y) T s(a,y) k := by
  have hn := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  have L : C.StrongBounds s(a,x) s(x,y) s(a,y) := .inl ⟨hf,hf.trans D.long⟩
  exact (C.strong_exclusion h hi D.single (by simp [tri]) (by simp [tri]) (tip_edge _ _ _)
    (by rw [ne_eq,Sym2.eq_iff]; grind only) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    (by rw [ne_eq,Sym2.eq_iff]; grind only) L).2.1

end OrderedLists
end
end Tuza.ColorPlan

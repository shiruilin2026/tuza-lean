import Tuza.LateG
import Tuza.LocalLate
import Tuza.ZPayment
import Tuza.DuoTickets
import Tuza.MarkEmbed

/-! # Grouping growing triples with the remaining fans (§21)

A member contributes the endpoints of its long demand to the common
activation test. The short addition J of a growing triple belongs to
the long account, while the two old short contacts use the common red.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

structure Growing21 (C : ColorPlan G F) (a x y u v : V) : Prop where
  one : C.TripleOne (tri a x y) s(x,y) s(a,x) s(a,y) s(a,u) s(x,v)
  added : C.BaseKey s(a,x) s(x,v)
  join : C.LongJoin a x y v

inductive LatePair (C : ColorPlan G F) : Edges V → Sym2 V → Sym2 V → Prop where
  | fan {a x y u : V} (Z : C.ClassZ a x y u) : LatePair C (tri a x y) s(x,y) s(a,u)
  | grows {a x y u v : V} (A : C.Growing21 a x y u v) : LatePair C (tri a x y) s(x,y) s(a,u)

include h in
theorem TripleOne.toLatePair (A : C.TripleOne S e f g r t)
    (hchange : C.fullTriangles f ≠ C.basicTriangles f) : C.LatePair S e r := by
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := A.coordinates h.feasible
  obtain ⟨u,rfl,_⟩ := A.paired_red h.feasible
  have hb : C.baseTriangles s(a,x) ≠ ∅ := by
    intro hb
    exact hchange (by rw [(A.short_lists h).1,hb,union_empty])
  obtain ⟨k,hk⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr hb)
  obtain rfl := A.short_base h hk
  obtain ⟨v,rfl,H⟩ := A.long_join h.feasible hk
  exact .grows ⟨A,hk,H⟩

namespace Growing21
variable (A : C.Growing21 a x y u v)
include A

theorem basic_vertices (hf : IsFeasible (triangles G) F) :
    tri a x u ∈ triangles G ∧ tri a y u ∈ triangles G := by
  obtain ⟨d,hd,_,_,ht,hu⟩ := A.one.paired_red hf
  obtain rfl : u = d := by simp only [Sym2.eq_iff] at hd; grind only
  exact ⟨by rwa [tri_edges],by rwa [tri_edges]⟩

theorem added_tri (hf : IsFeasible (triangles G) F) :
    {s(a,x),s(a,v),s(x,v)} ∈ triangles G := by
  rw [← book_sides]
  rw [tri_swap_last]
  exact A.join.triangle hf

theorem added_slot (hf : IsFeasible (triangles G) F) :
    {s(a,x),s(a,v),s(x,v)} ∈ C.baseTriangles s(a,x) := by
  obtain ⟨d,hd⟩ := A.join.base
  exact C.mem_baseTriangles.mpr ⟨A.added_tri hf,_,_,_,hd,.inl A.one.mid.basic.1,rfl⟩

include h
theorem red_actual : s(a,u) ∈ G.edgeSet ∧ Apart s(a,u) s(x,y) := by
  obtain ⟨hx,hy⟩ := A.basic_vertices h.feasible
  obtain ⟨_,_,_⟩ := tri_distinct hx
  obtain ⟨_,_,_⟩ := tri_distinct hy
  refine ⟨triangle_subset_edges G hx (tip_edge _ _ _),fun p hp hq => ?_⟩
  simp only [Sym2.mem_iff] at hp hq
  grind only

theorem first_tips : C.basicTips a x = {u} := by
  have hm : tri a x u ∈ C.basicTriangles s(a,x) := by
    obtain ⟨d,hd,hx,_,ht,_⟩ := A.one.paired_red h.feasible
    obtain rfl : u = d := by simp only [Sym2.eq_iff] at hd; grind only
    exact C.mem_basicTriangles.mpr ⟨(A.basic_vertices h.feasible).1,_,hx,_,A.one.first.basic.1,tri_edges _ _ _⟩
  have hc : (C.basicTips a x).card = 1 := by
    rw [C.card_basicTips,←C.card_basicKeys A.one.single A.one.left,A.one.first,card_singleton]
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (C.basic_tip_triangle.mpr hm))
    (by rw [card_singleton,hc]) |>.symm

theorem second_tips : C.basicTips a y = {u} := by
  have hm : tri a y u ∈ C.basicTriangles s(a,y) := by
    obtain ⟨d,hd,_,hy,_,_⟩ := A.one.paired_red h.feasible
    obtain rfl : u = d := by simp only [Sym2.eq_iff] at hd; grind only
    exact C.mem_basicTriangles.mpr ⟨(A.basic_vertices h.feasible).2,_,hy,_,A.one.first.basic.1,tri_edges _ _ _⟩
  have hc : (C.basicTips a y).card = 1 := by
    rw [C.card_basicTips,←C.card_basicKeys A.one.single A.one.right,A.one.second,card_singleton]
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (C.basic_tip_triangle.mpr hm))
    (by rw [card_singleton,hc]) |>.symm

/-- An unpaid incidence is either paid by the common red, the growing
short option, the old long contact, or the second long contact. -/
theorem fallback (I : C.Incidence (tri a x y) T e k) (hn : ¬ K.secured b σ c T)
    {D : Finset V} (ha : s(x,y).toFinset ⊆ D) (wide : Bool)
    (hm : Disjoint T (Cut.redPayment s(a,u) D wide c)) :
    (T = {s(a,x),s(a,v),s(x,v)} ∧ act s(a,x) s(a,v) c) ∨
    (T = {s(x,y),s(y,v),s(x,v)} ∧ act s(x,y) s(y,v) c) ∨
    T ∈ C.baseTriangles s(x,y) := by
  obtain ⟨p,hp,t,he,_,hc,ht,_⟩ := Requests.uncovered K b σ c I hn h.feasible
  have hs := I.2.2.1
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · rw [(A.one.short_lists h).1] at ht
    rcases mem_union.mp ht with hb|hb
    · exact (short_red_payment h (A.first_tips h) hb A.one.first.basic.1 I hn (ha (by simp)) wide hm).elim
    have hq := card_le_one.mp (A.one.short_lists h).2 _ hb _ (A.added_slot h.feasible)
    rw [hq] at hn
    exact .inl ⟨hq,BlockKit.unpaid_act hn I.2.2.2.1 (A.join.base.blue h.feasible)⟩
  · rw [A.one.no_other_growth h A.added] at ht
    exact (short_red_payment h (A.second_tips h) ht A.one.first.basic.1 I hn (ha (by simp)) wide hm).elim
  rw [A.one.long_list h A.added] at ht
  refine .inr ((mem_union.mp ht).imp_left ?_)
  intro hb
  subst T
  obtain ⟨rfl,rfl⟩ := Requests.sole_presentation h.feasible A.one.single A.one.long A.one.mid
      A.join.longTri hp hb
  exact ⟨rfl,hc⟩

end Growing21
include h in
theorem LatePair.red_actual (A : C.LatePair S e r) : r ∈ G.edgeSet ∧ Apart r e := by
  cases A with
  | grows A => exact A.red_actual h
  | fan Z => exact (show C.FanWitness _ _ _ from ⟨Z.single,_,_,_,_,rfl,rfl,rfl,Z.lengths⟩).red_actual

end
end Tuza.ColorPlan

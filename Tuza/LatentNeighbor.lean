import Tuza.LatentTrade

/-! # A long edge of an adjacent fan with two different books (§10.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {a x y u p z d b : V}
    {i j I J : PageGroup (Sym2 V)} {e f k : Sym2 V}
    (h : IsOptimal (triangles G) F) (R : C.OrdinaryChoice a y p i j)

namespace FanGate
variable (M : C.FanGate x a y u b)
    (B : C.SpokeFan b x u d I J)
include h M R B

omit h R in
theorem outside_tip : d ≠ a ∧ d ≠ y := by
  have bad (he : s(x,d) ∈ tri x a y) : False := B.offLeft
    (mem_biUnion.mpr ⟨_,C.single_ordinary M.single,by simpa using he⟩)
  exact ⟨fun he => bad (by rw [he]; simp [tri]),fun he => bad (by rw [he]; simp [tri])⟩

omit B R in
theorem book_excludes (ho : ¬∃ L ∈ books (F \ C.B), s(a,x) ∈ closings G L)
    (hI : I ∈ books (F \ C.B)) (hv : OnGroup I x ∨ OnGroup I u) : ¬ OnGroup I a := by
  intro ha
  rcases hv with hx|hu
  · apply ho
    obtain ⟨hIF,hc⟩ := mem_filter.mp hI
    have hne : I ≠ {tri x a y} := by rintro rfl; simp at hc
    refine ⟨I,hI,mem_closings.mpr ⟨triangle_subset_edges G M.triad (by rw [Sym2.eq_swap]; simp),
      disjoint_right.mp (h.feasible.disjoint (mem_sdiff.mp hIF).1 M.single hne)
        (by rw [Sym2.eq_swap]; simp [tri]),?_⟩⟩
    intro t ht
    rcases Sym2.mem_iff.mp ht with rfl|rfl <;> assumption
  exact exterior_miss hI (triangle_subset_edges G M.triad (by simp)) M.outer ha hu

omit B in
set_option maxHeartbeats 750000 in
theorem extra_short {v : V}
    (hv : v = x ∨ v = u) (hI : I ∈ books (F \ C.B))
    (he : s(v,d) ∈ support I) (hn : s(v,d) ∉ core (F \ C.B))
    (ht : tri b v d ∈ triangles G) (hout : s(b,d) ∉ extended G F)
    (hd : d ≠ a ∧ d ≠ y) (hd' : d ≠ x ∧ d ≠ u)
    (ha : ¬ OnGroup I a) (hy : s(y,p) ∉ support I) : False := by
  have h₁ := M.distinct h.feasible
  have h₂ := M.choice_out h.feasible R
  obtain ⟨z,⟨k,W⟩,hzb,hzd⟩ := (C.basic_tips_three M.lengths.long).avoid b d
  have h₃ := M.witness_out h.feasible R W
  simp at h₁ h₂ h₃
  have hW : tri x a u ∈ triangles G := by rw [book_sides]; exact M.triad
  have hrw : Disjoint (tri a y p) (tri x a u) := by
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hra : Disjoint (tri a y p) (tri b v d) := by
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hwa : Disjoint (tri x a u) (tri b v d) := by
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  obtain ⟨hp,hp3⟩ := three_disjoint R.triangle hW ht hrw hra hwa
  let D : GroupFamily (Sym2 V) := {{tri x a y},{tri x u b}}
  obtain ⟨hD,hD6⟩ := M.deleted (H := F) sdiff_subset
  have hS : tri x a y ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have hK : tri x u b ⊆ occupied D := IsFeasible.single_sub (by simp [D])
  have hw : Within D {x,a,y,u,b} :=
    (Within.one (by simp) (by simp) (by simp)).add (by simp) (by simp) (by simp)
  have hwit := (show C.HasBasicTip x y z from ⟨_,W⟩).ready h.feasible hD hw
    (by simp; grind only) (hS (by simp [tri]))
  refine R.third_gain h hI he hn (fun hm => ha ⟨_,hm,by simp⟩) hy hD hp
    (by rw [hp3,hD6]) ?_ hwit ?_
  · intro f hf hfo
    have hxa := hS (by simp [tri] : s(x,a) ∈ _)
    have hay := hS (by simp [tri] : s(a,y) ∈ _)
    have hxu := hK (by simp [tri] : s(x,u) ∈ _)
    have hbv := hK (show s(b,v) ∈ _ by rcases hv with rfl|rfl <;> rw [Sym2.eq_swap] <;> simp [tri])
    have hau : s(a,u) ∉ occupied F := fun hm => M.outer (mem_union_left _ hm)
    have hbd : s(b,d) ∉ occupied F := fun hm => hout (mem_union_left _ hm)
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,book_sides,mem_insert,
      mem_singleton] at hf
    simp only [mem_insert,mem_singleton]
    grind only
  simp only [biUnion_insert,singleton_biUnion,id_eq,disjoint_union_left,
    book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
    mem_singleton,Sym2.eq_iff]
  grind only

theorem distinct_books (hij : I ≠ J)
    (ho : ¬∃ L ∈ books (F \ C.B), s(a,x) ∈ closings G L) : False := by
  have hout := M.outside_tip B
  have hn := B.distinct h.feasible
  simp at hn
  have hd : d ≠ x ∧ d ≠ u := by grind only
  by_cases hy : s(y,p) ∈ support I
  · have hy' := disjoint_left.mp (B.separate h hij) hy
    exact M.extra_short h R (.inr rfl) B.second B.right B.offRight B.triRight B.outer
      hout hd (M.book_excludes h ho B.second (.inr ⟨_,B.right,by simp⟩)) hy'
  exact M.extra_short h R (.inl rfl) B.first B.left B.offLeft B.triLeft B.outer
    hout hd (M.book_excludes h ho B.first (.inl ⟨_,B.left,by simp⟩)) hy

end FanGate
end Tuza.ColorPlan

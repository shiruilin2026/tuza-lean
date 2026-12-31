import Tuza.LatentTrade

/-! # A fan with one spoke and one single partner (§10.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {a x y u p z d b : V}
    {i j I J : PageGroup (Sym2 V)} {e f k : Sym2 V}
    (h : IsOptimal (triangles G) F) (R : C.OrdinaryChoice a y p i j)

include h

set_option maxHeartbeats 600000 in
theorem FanLengths.mixed_guard (A : C.FanLengths a x y u) (hs : {tri a x y} ∈ F)
    (hx : C.OrdinarySpoke s(x,u))
    (hy : ∃ Q : Finset (Sym2 V), {Q} ∈ F ∧ s(y,u) ∈ Q) :
    ¬ C.OrdinaryChoice a y p i j := by
  intro U
  obtain ⟨I,hI,he,hn⟩ := hx
  obtain ⟨Q,hQ,hyu⟩ := hy
  obtain ⟨hout,hw,_⟩ := A.exterior h hs
  have hnd := A.apart h U hs
  simp at hnd
  have ha : s(a,p) ∉ support I := by
    intro hm
    exact exterior_miss hI (triangle_subset_edges G hw (by simp [tri])) hout
      ⟨_,hm,by simp⟩ ⟨_,he,by simp⟩
  have hy' : s(y,p) ∉ support I := by
    intro hm
    have hh := (h.feasible.mono sdiff_subset).across_single (C.single_ordinary hs)
      (by simp [tri] : s(x,y) ∈ _) hI he ⟨_,hm,by simp⟩
    obtain ⟨hIF,hc⟩ := mem_filter.mp hI
    have heq := h.feasible.owner (mem_sdiff.mp hIF).1 hQ hh.1 (by simpa using hyu)
    simp [heq] at hc
  obtain ⟨z,hz,hzu,hzp⟩ := (C.basic_tips_three A.long).avoid u p
  have hxyz := tri_distinct hz.choose_spec.1
  have hza : z ≠ a := by
    rintro rfl
    obtain ⟨k,B⟩ := hz
    apply B.2.1
    apply mem_union_left
    apply IsFeasible.single_sub hs
    rcases B.openTip.side with rfl|rfl <;> rw [Sym2.eq_swap] <;> simp [tri]
  let D : GroupFamily (Sym2 V) := {{tri a x y}}
  have hd : D ⊆ F := singleton_subset_iff.mpr hs
  have hwit := hz.ready h.feasible hd
    (show Within D {a,x,y} from Within.one (by simp) (by simp) (by simp))
    (by simp; grind only) (IsFeasible.single_sub (show {tri a x y} ∈ D by simp [D]) (by simp [tri]))
  have hdis : Disjoint (tri a y p) (tri a x u) := by
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hne : tri a y p ≠ tri a x u :=
    fun hh => disjoint_left.mp hdis (by simp [tri] : s(a,y) ∈ _) (by rw [← hh]; simp [tri])
  have hp : IsPacking (triangles G) {tri a y p,tri a x u} :=
    ((empty_packing _).insert hw (by simp)).insert U.triangle (by simpa using hdis)
  refine U.third_gain h hI he hn ha hy' hd hp (by simp [D,score,books,hne]) ?_ hwit ?_
  · intro f hf hfo
    have ht : tri a x y ⊆ occupied D := IsFeasible.single_sub (by simp [D])
    have hax := ht (by simp [tri] : s(a,x) ∈ _)
    have hay := ht (by simp [tri] : s(a,y) ∈ _)
    have hau : s(a,u) ∉ occupied F := fun hm => hout (mem_union_left _ hm)
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,book_sides,mem_insert,
      mem_singleton] at hf
    simp only [mem_insert,mem_singleton]
    grind only
  simp only [biUnion_insert,singleton_biUnion,id_eq,disjoint_union_left,
    book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
    mem_singleton,Sym2.eq_iff]
  grind only

end Tuza.ColorPlan

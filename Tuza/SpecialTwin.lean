import Tuza.SpecialLists

/-! # Two special bases meeting at a vertex (§7.1)

The four endpoints of the closings are distinct. No tagged graph
edge joins one closing to the other. In particular a witness on either
single cannot use the other closing as its partner.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w a b j l m t : V} {r k : Sym2 V}

structure Twin (C : ColorPlan G F) (P Q : PageGroup (Sym2 V))
    (u v w x y z a b j : V) : Prop where
  left : C.SpecialFrame P u v w x y z
  right : C.SpecialFrame Q w v u a b j
  diff : tri x y z ≠ tri a b j

/-- A witness selected on a demand away from the test triangle. -/
structure Pick (C : ColorPlan G F) (u w x y z l t : V) (r : Sym2 V) : Prop where
  side : l = x ∨ l = y
  witness : C.OpenTip l z t r
  avoid : z = w → t ≠ u

namespace Twin
variable (D : C.Twin P Q u v w x y z a b j)
include D

theorem flip : C.Twin Q P w v u a b j x y z := ⟨D.right,D.left,D.diff.symm⟩

theorem swap : C.Twin P Q u v w y x z a b j :=
  ⟨D.left.swap,D.right,by rw [tri_swap]; exact D.diff⟩

theorem books_ne (h : IsFeasible (triangles G) F) : P ≠ Q := by
  rintro rfl
  obtain ⟨hp,hpc⟩ := mem_filter.mp D.left.book
  have hc := (h.valid _ (mem_sdiff.mp hp).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hpc] at hc
  have heq := card_le_one.mp (by omega : (fixedEdges P).card ≤ 1) _ D.left.base _ D.right.base
  have hd := tri_distinct D.left.triangle
  rw [Sym2.eq_iff] at heq
  grind only

theorem corners (h : IsFeasible (triangles G) F)
    (hl : l = x ∨ l = y) (hm : m = a ∨ m = b) : l ≠ m := by
  rintro rfl
  have h₁ : s(v,l) ∈ support P := by
    rcases hl with rfl | rfl
    · exact D.left.toClosingSite.reverse.spoke h
    · exact D.left.toClosingSite.reverse.swap.spoke h
  have h₂ : s(v,l) ∈ support Q := by
    rcases hm with rfl|rfl
    · exact D.right.toClosingSite.reverse.spoke h
    · exact D.right.toClosingSite.reverse.swap.spoke h
  exact D.books_ne h (h.owner (mem_sdiff.mp (mem_filter.mp D.left.book).1).1
    (mem_sdiff.mp (mem_filter.mp D.right.book).1).1 h₁ h₂)

theorem separate (h : IsFeasible (triangles G) F) :
    Disjoint (tri x y z) (tri a b j) := by
  simpa using (show Disjoint (support {tri x y z}) (support {tri a b j}) from
    h.disjoint D.left.single D.right.single (by simpa using D.diff))

theorem cross (h : IsOptimal (triangles G) F)
    (hl : l = x ∨ l = y) (hm : m = a ∨ m = b)
    (he : s(l,m) ∈ G.edgeSet) (hk : C.Tag s(l,m) k) : False := by
  obtain ⟨H,ho,hsub,_,hout⟩ := C.expose_tagged h hk
  have hP := hsub (mem_filter.mp D.left.book).1
  have hQ := hsub (mem_filter.mp D.right.book).1
  have h₁ : s(v,l) ∈ support P ∧ C.OrdinarySpoke s(v,l) := by
    have M := D.left.toClosingSite.reverse
    rcases hl with rfl|rfl
    · exact ⟨M.spoke h.feasible,by rw [Sym2.eq_swap]; exact M.ordinary_spoke h.feasible⟩
    · exact ⟨M.swap.spoke h.feasible,by rw [Sym2.eq_swap]; exact M.swap.ordinary_spoke h.feasible⟩
  have h₂ : s(v,m) ∈ support Q ∧ C.OrdinarySpoke s(v,m) := by
    have M := D.right.toClosingSite.reverse
    rcases hm with rfl|rfl
    · exact ⟨M.spoke h.feasible,by rw [Sym2.eq_swap]; exact M.ordinary_spoke h.feasible⟩
    · exact ⟨M.swap.spoke h.feasible,by rw [Sym2.eq_swap]; exact M.swap.ordinary_spoke h.feasible⟩
  have hav : Avoidable H {s(v,l),s(v,m)} := by
    intro i hi
    by_cases hi' : i = P
    · subst i
      obtain ⟨p,hp,hout⟩ := ho.feasible.avoid_noncore (h₁.2.off_core ho.feasible hsub) P hP
      exact ⟨p,hp,disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hout,
        disjoint_singleton_left.mpr fun hvm => D.books_ne h.feasible
          (ho.feasible.owner hP hQ (subset_support hp hvm) h₂.1)⟩⟩
    obtain ⟨p,hp,hout⟩ := ho.feasible.avoid_noncore (h₂.2.off_core ho.feasible hsub) i hi
    exact ⟨p,hp,disjoint_insert_left.mpr ⟨fun hvl =>
      hi' (ho.feasible.owner hi hP (subset_support hp hvl) h₁.1),hout⟩⟩
  have ht := triangle_mem G (show G.Adj v l from ho.feasible.support_edge hP h₁.1)
    (show G.Adj l m from he) (show G.Adj v m from ho.feasible.support_edge hQ h₂.1).symm
  have hv : ValidGroup (triangles G) {tri v l m} := .inl ⟨_,ht,rfl⟩
  have hbad := ho.exchange_avoidable (triangles_triple G) (empty_subset H)
    hv.feasible (by simpa using hav : Avoidable (H \ ∅) {s(v,l),s(v,m)}) (by
      intro e he ho
      simp only [occupied_singleton,support_singleton,book_sides,mem_insert,mem_singleton] at he
      rw [sdiff_empty] at ho
      simp only [mem_insert,mem_singleton]
      grind only)
  have hc : ({s(v,l),s(v,m)} : Finset _).card ≤ 2 := card_le_two
  rw [score_single,show score (∅ : GroupFamily (Sym2 V)) = 0 from rfl] at hbad
  omega

theorem miss_closing (h : IsOptimal (triangles G) F) (hl : l = x ∨ l = y)
    (ht : C.OpenTip l z t r) : s(a,b) ∉ tri l z t := by
  have hla := D.corners h.feasible hl (.inl rfl)
  have hlb := D.corners h.feasible hl (.inr rfl)
  intro he
  have heq : s(a,b) = s(z,t) := by
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at he ⊢
    grind only
  obtain ⟨_,hk⟩ := ht.classed
  rcases ht.side with hlt|hzt
  · rw [hlt] at hk
    have hm : t = a ∨ t = b := by rw [Sym2.eq_iff] at heq; grind only
    exact D.cross h hl hm (triangle_subset_edges G ht.triangle (tip_edge _ _ _)) hk
  · rw [hzt,← heq] at hk
    exact C.tag_out h.feasible hk (IsFeasible.single_sub
      (C.single_ordinary D.right.single) (by simp [tri]))

theorem misses (h : IsFeasible (triangles G) F) (W : C.Pick u w x y z l t r) :
    Disjoint (tri u v w) (tri l z t) := by
  have hv : s(v,w) ∈ occupied (F \ C.B) := by
    rw [Sym2.eq_swap]
    exact support_subset_occupied (mem_filter.mp D.right.book).1 (fixed_subset _ D.right.base)
  exact D.left.disjoint h W.side
    (fun he => ⟨W.avoid he,D.left.missed_v h hv W.side W.witness he⟩)

end Twin
end Tuza.ColorPlan

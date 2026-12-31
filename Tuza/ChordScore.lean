import Tuza.ExteriorChords
import Tuza.PackChords

/-! # Scoring the internal witnesses for one or two exterior chords -/
namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

include M h
theorem path_score {Q} (q : OuterEdge G F x y)
    (hw : Prepared G F (tripleD a b c x y z) {tri a b c,tri a x y} Q 3) : False := by
  have hd : Disjoint (tri a b c) (tri a x y) :=
    ((disjoint_union_right.mp M.chord_disjoint).1).symm
  have hn : tri a b c ≠ tri a x y := fun he => disjoint_left.mp hd
    (tip_edge _ _ _) (he ▸ tip_edge _ _ _)
  have hp : IsPacking (triangles G) {tri a b c,tri a x y} :=
    ((empty_packing _).insert (M.chord_triangle h.feasible q.1) (by simp)).insert M.abc
      (by simpa using hd)
  refine h.many_partners (triangles_triple G) (M.deleted.trans sdiff_subset) hp hw.pack hw.clear
    ?_ hw.paid ?_ ?_
  · intro e he ho
    have hex : e ≠ s(x,y) := fun heq => q.free (heq ▸ ho)
    rw [occupied_eq]
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union] at he ⊢
    grind only
  · rw [M.points,hw.size,card_pair hn]
  · exact .inl (by rw [M.group_count,card_pair hn]; decide)

theorem pair_score {Q} (q : OuterEdge G F x y) (r : OuterEdge G F x z)
    (hw : Prepared G F (tripleD a b c x y z) {tri a b c,tri a x y,tri b x z} Q 1) :
    False := by
  have hd := M.nodup
  simp at hd
  have hd1 : Disjoint (tri a b c) (tri a x y) :=
    ((disjoint_union_right.mp M.chord_disjoint).1).symm
  have hd2 : Disjoint (tri a b c) (tri b x z) := by
    rw [tri_swap]
    exact ((disjoint_union_right.mp M.swapAB.chord_disjoint).1).symm
  have hd3 : Disjoint (tri a x y) (tri b x z) := by
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hp : IsPacking (triangles G) {tri a b c,tri a x y,tri b x z} := by
    refine IsPacking.insert ?_ M.abc (by simp [hd1,hd2])
    refine IsPacking.insert ?_ (M.chord_triangle h.feasible q.1) (by simp [hd3])
    exact (empty_packing _).insert (M.swapAB.chord_triangle h.feasible r.1) (by simp)
  have neq {S T : Finset (Sym2 V)} (hs : S ∈ triangles G) (hh : Disjoint S T) : S ≠ T := by
    obtain ⟨u,hu⟩ := (triangles_triple G).ne hs
    exact fun he => disjoint_left.mp hh hu (he ▸ hu)
  have hc : ({tri a b c,tri a x y,tri b x z} : Finset _).card = 3 := by
    simp [neq M.abc hd1,neq M.abc hd2,neq (M.chord_triangle h.feasible q.1) hd3]
  refine h.many_partners (triangles_triple G) (M.deleted.trans sdiff_subset) hp hw.pack hw.clear
    ?_ hw.paid ?_ ?_
  · intro e he ho
    have hex : e ≠ s(x,y) := fun heq => q.free (heq ▸ ho)
    have hex' : e ≠ s(x,z) := fun heq => r.free (heq ▸ ho)
    rw [occupied_eq]
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union] at he ⊢
    grind only
  · rw [M.points,hw.size,hc]; decide
  · exact .inr (by rw [M.points,hw.size,hc]; decide)

end Tuza.ColorPlan.ThreeFrame

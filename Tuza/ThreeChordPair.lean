import Tuza.PairOrdinary
import Tuza.MarkedChord

/-! # Two chords with one exterior edge (§5)

Once xy and xz are both exposed, any free witness on cy that avoids
xy is external. Otherwise the third loose edge yz would complete an
uncovered triangle. The two internal witnesses and one external
witness together give a strict score gain.
-/

namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u : V} {r k : Sym2 V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (q : s(x, y) ∈ G.edgeSet) (p : s(x, z) ∈ G.edgeSet)
    (hq : s(x, y) ∉ occupied H) (hp : s(x, z) ∉ occupied H)

include M h
include ho hsub q p hq hp in
theorem free_pair_score {Q}
    (hw : Prepared G H (tripleD a b c x y z) {tri a b c,tri a x y,tri b x z} Q 1) :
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
  have hpack : IsPacking (triangles G) {tri a b c,tri a x y,tri b x z} := by
    refine IsPacking.insert ?_ M.abc (by simp [hd1,hd2])
    refine IsPacking.insert ?_ (M.chord_triangle h.feasible q) (by simp [hd3])
    exact (empty_packing _).insert (M.swapAB.chord_triangle h.feasible p) (by simp)
  have neq {S T : Finset (Sym2 V)} (hs : S ∈ triangles G) (hh : Disjoint S T) : S ≠ T := by
    obtain ⟨u,hu⟩ := (triangles_triple G).ne hs
    exact fun he => disjoint_left.mp hh hu (he ▸ hu)
  have hc : ({tri a b c,tri a x y,tri b x z} : Finset _).card = 3 := by
    simp [neq M.abc hd1,neq M.abc hd2,neq (M.chord_triangle h.feasible q) hd3]
  refine ho.many_partners (triangles_triple G) (M.deleted.trans hsub) hpack hw.pack hw.clear
    ?_ hw.paid ?_ ?_
  · intro e he ho
    have hex : e ≠ s(x, y) := fun heq => hq (heq ▸ ho)
    have hex' : e ≠ s(x, z) := fun heq => hp (heq ▸ ho)
    rw [occupied_eq]
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union] at he ⊢
    grind only
  · rw [M.points,hw.size,hc]; decide
  · exact .inr (by rw [M.points,hw.size,hc]; decide)

include ho hsub q p hq hp in
theorem free_pair_tip (w : C.OpenTip c y u r) (hr : r ≠ s(x, y)) (hfree : r ∉ occupied H) :
    False := by
  have hout : r ∉ tri x y z := by
    intro hm
    obtain ⟨f,_,heq⟩ := w.edge
    have ht := w.triangle
    rw [heq] at ht
    have he : r ∈ G.edgeSet := triangle_subset_edges G ht (by simp)
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with heq'|heq'|heq'
    · exact hr heq'
    · obtain ⟨v,hv,hvr⟩ := tip_end ht (w.ends heq).1 (w.ends heq).2
      have hne := M.nodup
      simp at hne
      rw [Sym2.mem_iff] at hv
      have hh := hvr.symm.trans heq'
      rw [Sym2.eq_iff] at hh
      grind only
    · rw [heq'] at he hfree
      have hT := triangle_mem G q he (show G.Adj x z from p).symm
      obtain ⟨e,he',heo⟩ := ho.occupied_cover (triangles_triple G) _ hT
      rw [book_sides,mem_insert,mem_insert,mem_singleton] at he'
      rcases he' with rfl|rfl|rfl
      · exact hq heo
      · exact hp heo
      · exact hfree heo
  obtain ⟨hw,hu⟩ := M.ready_off_chords h ho hsub (by simp [tri]) w hout hfree
  obtain ⟨_,hq'⟩ := Prepared.chordPair M.nodup hw hu
  exact M.free_pair_score h ho hsub q p hq hp hq'

/-- The second chord xz is exterior. The first chord xy may lie in a
block. If so, its exposure preserves any basic option at cy. -/
theorem ordinary_two_chords (D : C.OrdinaryPair c a y) (hxy : s(x, y) ∈ G.edgeSet)
    (ht : C.Tag s(x, y) k) (hxz : OuterEdge G F x z) : False := by
  by_cases he : s(x, y) ∈ extended G F
  · obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_tagged h ht
    obtain ⟨u,_,_,⟨r,hr⟩,_⟩ := D.flip.basic_neighbors h M.acy
    exact M.free_pair_tip h ho hsub hxy hxz.1 hfree (fun hm => hxz.2 (hback hm)) hr.openTip
      (fun heq => hr.2.1 (heq.symm ▸ he)) (fun hm => hr.2.1 (hback hm))
  have q : OuterEdge G F x y := ⟨hxy,he⟩
  obtain ⟨u,r,wu,hne⟩ := D.flip.off_outer h M.acy q.flip
  obtain ⟨_,hh⟩ := wu.classed
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_tagged h hh
  exact M.free_pair_tip h ho hsub hxy hxz.1 (fun hm => he (hback hm))
    (fun hm => hxz.2 (hback hm)) wu (by rw [Sym2.eq_swap]; exact hne) hfree

end Tuza.ColorPlan.ThreeFrame

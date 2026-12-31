import Tuza.BasicCycle
import Tuza.SingleMark

/-!
# One marked witness when chords may lie in blocks

Only an exterior chord can obstruct a basic witness. If the marked edge
is itself a chord, expose that edge and insert its internal triangle.
Of the four remaining demands at least three use basic tips. Retain
those three, even when the lost demand is an end of the path.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z l m t u v w : V} {r : Sym2 V}

/-- The consecutive demands bx,bz,cz still suffice when cy has no
basic tip. -/
theorem Prepared.chordMiddle (hn : [a,b,c,x,y,z].Nodup)
    (h0 : AtDemand G H D b x u) (ht0 : u ∉ ({a,b,c,x,y,z} : Finset V))
    (h1 : AtDemand G H D b z v) (ht1 : v ∉ ({a,b,c,x,y,z} : Finset V))
    (h2 : AtDemand G H D c z w) (ht2 : w ∉ ({a,b,c,x,y,z} : Finset V))
    (hn01 : u ≠ v) (hn12 : v ≠ w) :
    ∃ Q, Prepared G H D {tri a b c,tri a x y} Q 3 := by
  simp at hn
  have ma : a ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mz : z ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have clear {i j k : V} (hk : k ∉ ({a,b,c,x,y,z} : Finset V))
      (h0 : s(i,j) ∉ tri a b c) (h1 : s(i,j) ∉ tri a x y) :
      ∀ T ∈ ({tri a b c,tri a x y} : Finset _), Disjoint (tri i j k) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨outside_clear hk (on_triangle ma mb mc) h0,outside_clear hk (on_triangle ma mx my) h1⟩
  have hq : Prepared G H D {tri a b c,tri a x y} ∅ 0 := .empty
  have hq := hq.add h0 (clear ht0
    (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)) (by simp)
  have hq := hq.add h1 (clear ht1
    (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)) (by
      simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
      exact outside_separate mb mz mb mx ht1 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn01.symm))
  refine ⟨_,hq.add h2 (clear ht2
    (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)) ?_⟩
  simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨outside_separate mc mz mb mz ht2 ht1
    (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn12.symm),
    outside_separate mc mz mb mx ht2 ht0
      (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))⟩

namespace ColorPlan

/-- All graph edges among the extras lie in the extended support.
They may in particular be block edges. -/
def NoOuterChords (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (x y z : V) : Prop :=
  ∀ e ∈ tri x y z, e ∈ G.edgeSet → e ∈ extended G F

theorem NoOuterChords.of_edges (hxy : ¬ OuterEdge G F x y) (hxz : ¬ OuterEdge G F x z)
    (hyz : ¬ OuterEdge G F y z) : NoOuterChords G F x y z := by
  intro e he hg
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact by_contra fun hn => hxy ⟨hg,hn⟩
  · exact by_contra fun hn => hxz ⟨hg,hn⟩
  · exact by_contra fun hn => hyz ⟨hg,hn⟩

theorem NoOuterChords.swapAB (h : NoOuterChords G F x y z) : NoOuterChords G F x z y := by
  unfold NoOuterChords
  rw [tri_swap_last]
  exact h

theorem NoOuterChords.swapBC (h : NoOuterChords G F x y z) : NoOuterChords G F y x z := by
  unfold NoOuterChords
  rw [tri_swap]
  exact h

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (hn : NoOuterChords G F x y z) (ho : IsOptimal (triangles G) H)
    (hsub : F \ C.B ⊆ H) (he : occupied H ⊆ extended G F)

include M h ho hsub in
/-- The internal witness can be inserted in any reorientation with
its chord free. -/
theorem free_path_score {Q} (q : s(x,y) ∈ G.edgeSet) (hfree : s(x,y) ∉ occupied H)
    (hw : Prepared G H (tripleD a b c x y z) {tri a b c,tri a x y} Q 3) : False := by
  have hd : Disjoint (tri a b c) (tri a x y) :=
    ((disjoint_union_right.mp M.chord_disjoint).1).symm
  have hne : tri a b c ≠ tri a x y := fun ht => disjoint_left.mp hd
    (tip_edge _ _ _) (ht ▸ tip_edge _ _ _)
  have hp : IsPacking (triangles G) {tri a b c,tri a x y} :=
    ((empty_packing _).insert (M.chord_triangle h.feasible q) (by simp)).insert M.abc
      (by simpa using hd)
  refine ho.many_partners (triangles_triple G) (M.deleted.trans hsub) hp hw.pack hw.clear
    ?_ hw.paid ?_ ?_
  · intro e hm hoc
    have hex : e ≠ s(x,y) := fun heq => hfree (heq ▸ hoc)
    rw [occupied_eq]
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union] at hm ⊢
    grind only
  · rw [M.points,hw.size,card_pair hne]
  · exact .inl (by rw [M.group_count,card_pair hne]; decide)

include M h ho hsub in
/-- A tagged witness away from the chords has an external tip. -/
theorem ready_off_chords {a' x' : V} (hD : s(a',x') ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (hw : C.OpenTip a' x' u r) (hr : r ∉ tri x y z) (hfree : r ∉ occupied H) :
    AtDemand G H (tripleD a b c x y z) a' x' u ∧ u ∉ sixPoints a b c x y z := by
  obtain ⟨f,_,hform⟩ := hw.edge
  obtain ⟨k,hk⟩ := hw.classed
  have hout : u ∉ sixPoints a b c x y z := by
    intro hu
    exact hr (M.internal_chord h.feasible hD (hform ▸ hw.triangle) hk
      (hw.ends hform).1 (hw.ends hform).2 (by simpa [sixPoints] using hu))
  exact ⟨hw.ready ho.feasible hsub (M.deleted.trans hsub) inside hout
    (by rw [occupied_eq]; exact hD) hfree,hout⟩

include M h hn ho hsub he

theorem ready_basic_after {a' x' : V} (hD : s(a',x') ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (hw : C.HasBasicTip a' x' u) :
    AtDemand G H (tripleD a b c x y z) a' x' u ∧ u ∉ sixPoints a b c x y z := by
  obtain ⟨k,hk⟩ := hw
  have hedge : k ∈ G.edgeSet :=
    triangle_subset_edges G hk.1 (by obtain ⟨_,_,hh⟩ := hk.2.2; rw [hh]; simp)
  exact M.ready_off_chords h ho hsub hD hk.openTip
    (fun hm => hk.2.1 (hn _ hm hedge)) (fun hm => hk.2.1 (he hm))

theorem free_path (q : s(x,y) ∈ G.edgeSet) (hfree : s(x,y) ∉ occupied H)
    (hu : C.HasBasicTip b x u) (hv : C.HasBasicTip b z v) (hw : C.HasBasicTip c y w)
    (huv : u ≠ v) : False := by
  obtain ⟨h0,ht0⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) hu
  obtain ⟨h1,ht1⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) hv
  obtain ⟨h2,ht2⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) hw
  obtain ⟨Q,hQ⟩ := Prepared.chordPath M.nodup h0 ht0 h1 ht1 h2 ht2 huv
  exact M.free_path_score h ho hsub q hfree hQ

theorem free_middle (q : s(x,y) ∈ G.edgeSet) (hfree : s(x,y) ∉ occupied H)
    (hu : C.HasBasicTip b x u) (hv : C.HasBasicTip b z v) (hw : C.HasBasicTip c z w)
    (huv : u ≠ v) (hvw : v ≠ w) : False := by
  obtain ⟨h0,ht0⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) hu
  obtain ⟨h1,ht1⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) hv
  obtain ⟨h2,ht2⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) hw
  obtain ⟨Q,hQ⟩ := Prepared.chordMiddle M.nodup h0 ht0 h1 ht1 h2 ht2 huv hvw
  exact M.free_path_score h ho hsub q hfree hQ

end ThreeFrame

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (hxy : ¬ OuterEdge G F x y) (hxz : ¬ OuterEdge G F x z) (hyz : ¬ OuterEdge G F y z)
include M h hxy hxz hyz

/-- The exceptional witness at ax may also use an unmarked block edge.
When its tagged edge is a chord, insert the chord's internal witness
and retain three of the five prescribed basic witnesses. -/
theorem no_open_outer
    (hcy : CycleSix (fun u => ∃ r, C.OpenTip a x u r) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  have hn := NoOuterChords.of_edges hxy hxz hyz
  obtain ⟨_,_,_,_,_,_,⟨r,wr⟩,w1,w2,w3,w4,w5,h01,h12,h23,h34,h45,h50⟩ := hcy
  obtain ⟨k,hk⟩ := wr.classed
  obtain ⟨H,ho,hsub,he,hfree⟩ := C.expose_tagged h hk
  have hedge : r ∈ G.edgeSet :=
    triangle_subset_edges G wr.triangle (by obtain ⟨_,_,hh⟩ := wr.edge; rw [hh]; simp)
  by_cases hc : r ∈ tri x y z
  · rw [book_sides,mem_insert,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl
    · exact M.free_path h hn ho hsub he hedge hfree w1 w2 w4 h12
    · rw [Sym2.eq_swap] at hedge hfree
      exact M.swapAB.swapBC.free_middle h hn.swapAB.swapBC ho hsub he hedge hfree
        w3 w4 w5 h34 h45
    · rw [Sym2.eq_swap] at hedge hfree
      exact M.swapBC.swapAB.swapBC.free_path h hn.swapBC.swapAB.swapBC ho hsub he hedge hfree
        w2 w1 w5 h12.symm
  obtain ⟨h0,ht0⟩ := M.ready_off_chords h ho hsub (by simp [book_sides]) wr hc hfree
  obtain ⟨h1,ht1⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) w1
  obtain ⟨h2,ht2⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) w2
  obtain ⟨h3,ht3⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) w3
  obtain ⟨h4,ht4⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) w4
  obtain ⟨h5,ht5⟩ := M.ready_basic_after h hn ho hsub he (by simp [book_sides]) w5
  obtain ⟨_,hp⟩ := Prepared.cycle M.nodup h0 ht0 h1 ht1 h2 ht2 h3 ht3 h4 ht4 h5 ht5
    h01 h50.symm h12 h23 h34 h45
  exact M.impossible ho hsub hp

/-- Five basic tips and a basic or marked tip on ax. All three possible
extra-to-extra edges may belong to blocks. -/
theorem no_mark_outer
    (hcy : CycleSix (fun u => C.HasBasicTip a x u ∨ C.HasMarkedTip a x u)
      (C.HasBasicTip b x) (C.HasBasicTip b z) (C.HasBasicTip c z)
      (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  obtain ⟨u,v,w,p,q,t,hw,hrest⟩ := hcy
  refine M.no_open_outer h hxy hxz hyz ⟨u,v,w,p,q,t,?_,hrest⟩
  rcases hw with ⟨k,hk⟩|⟨r,_,hr⟩
  · exact ⟨k,hk.openTip⟩
  · exact ⟨r,hr⟩

end ThreeFrame
end ColorPlan
end Tuza

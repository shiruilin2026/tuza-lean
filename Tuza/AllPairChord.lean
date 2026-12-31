import Tuza.ChordBlocked

/-! # Three omissions with at least one chord, including medium lists (§5)

The two-chord exchange applies whenever two chords use separate blocks.
For a single chord use both end witnesses and a middle witness, unless
the chord blocks a medium end. In that case the chord is exterior and
the blocked-end exchange applies.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u v w : V} {r s t k l : Sym2 V}
    (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (A : C.AllPair a b x) (B : C.AllPair b c z) (D : C.AllPair c a y)

include h A in
theorem AllPair.long_side (hs : {tri a b x} ∈ F) :
    Two (C.HasBasicTip a x) ∨ Two (C.HasBasicTip b x) := by
  rcases A.cases with A|A|A
  · exact A.long_side h hs
  · exact .inr A.long
  exact .inl A.long

namespace ThreeFrame
include M h

theorem open_two_chords (hxy : s(x,y) ∈ G.edgeSet) (ht : C.Tag s(x,y) k)
    (hxz : s(x,z) ∈ G.edgeSet) (ht' : C.Tag s(x,z) l)
    (hsep : C.Separate s(x,z) s(x,y))
    (wv : C.OpenTip c y v s) (hs : s ≠ s(x,y)) (hsy : C.Separate s s(x,y)) : False := by
  have hsx : C.Separate s s(x,z) := by
    intro i hi hsi hxzi
    exact M.endpoint_off_x h wv hsy hi hsi (zone_on hxzi (by simp))
  obtain ⟨_,hv⟩ := wv.classed
  obtain ⟨H,ho,hsub,_,hfree,hx,hy⟩ := C.expose_separate_three h hv ht' ht hsx hsy hsep
  exact M.free_pair_tip h ho hsub hxy hxz hy hx wv hs hfree

include B D in
theorem all_two_chords (hxy : s(x,y) ∈ G.edgeSet) (ht : C.Tag s(x,y) k)
    (hxz : s(x,z) ∈ G.edgeSet) (ht' : C.Tag s(x,z) l)
    (hsep : C.Separate s(x,z) s(x,y)) : False := by
  rcases D.flip.end_or_base h M.acy
      (show s(y,x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxy) with
    ⟨v,s,wv,hs,hsy⟩|⟨q,hk,hb⟩
  · rw [Sym2.eq_swap (a := y) (b := x)] at hs hsy
    exact M.open_two_chords h hxy ht hxz ht' hsep wv hs hsy
  rcases B.end_or_base h M.bcz
      (show s(z,x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxz) with
    ⟨v,s,wv,hs,hsz⟩|⟨p,_⟩
  · rw [Sym2.eq_swap (a := z) (b := x)] at hs hsz
    exact M.swapAB.open_two_chords h hxz ht' hxy ht hsep.flip wv hs hsz
  obtain ⟨k,_,hk',_⟩ := hb
  obtain ⟨_,_,_,W,_⟩ := hk'.option
  rw [Sym2.eq_swap (a := y) (b := x)] at hk
  exact M.double_chord_pay h q.flip p.flip hk W

include A B D

theorem only_separate (hxy : s(x,y) ∈ G.edgeSet) (hk : C.Tag s(x,y) k)
    (hr : r ∈ tri x y z) (he : r ∈ G.edgeSet) (hh : C.Tag r l)
    (hsep : C.Separate r s(x,y)) : r = s(x,y) := by
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · rfl
  · exact False.elim (M.all_two_chords h B D hxy hk he hh hsep)
  rw [Sym2.eq_swap (a := x) (b := y)] at hxy hk hsep
  exact False.elim (M.swapBC.all_two_chords h B.flip A.flip hxy hk he hh hsep)

theorem external_request (hxy : s(x,y) ∈ G.edgeSet) (hk : C.Tag s(x,y) k) {p q : V}
    (wu : C.OpenTip p q u r) (hne : r ≠ s(x,y)) (hsep : C.Separate r s(x,y)) :
    r ∉ tri x y z := by
  obtain ⟨_,hr⟩ := wu.classed
  have hedge : r ∈ G.edgeSet :=
    triangle_subset_edges G wu.triangle (by obtain ⟨_,_,hh⟩ := wu.edge; rw [hh]; simp)
  exact fun hm => hne (M.only_separate h A B D hxy hk hm hedge hr hsep)

include hinj L

theorem unblocked_end (hxy : s(x,y) ∈ G.edgeSet) (hk : C.Tag s(x,y) k) :
    ∃ u r, C.OpenTip b x u r ∧ r ≠ s(x,y) ∧ C.Separate r s(x,y) := by
  rcases A.end_or_base h M.abx hxy with hh|⟨q,hb,hk'⟩
  · exact hh
  have honly : C.OnlyXY x y z := fun _ hr he _ hh =>
    M.only_separate h A B D hxy hk hr he hh (Separate.of_out q.2).flip
  exact False.elim (M.blocked_end h hinj L q honly B hb hk')

theorem all_chord_path (hxy : s(x,y) ∈ G.edgeSet) (hk : C.Tag s(x,y) k)
    (hb : Two (C.HasBasicTip b z)) : False := by
  obtain ⟨u,r,wu,hr,hrk⟩ := M.unblocked_end h hinj L A B D hxy hk
  obtain ⟨w,s,ww,hs,hsk⟩ := M.swapBC.unblocked_end h hinj L D.flip B.flip A.flip
    (show s(y,x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxy)
    (show C.Tag s(y,x) k by rw [Sym2.eq_swap]; exact hk)
  rw [Sym2.eq_swap (a := y) (b := x)] at hs hsk
  obtain ⟨v,⟨t,hv⟩,hvu⟩ := hb.avoid u
  have ht : t ≠ s(x,y) := by
    have hd := M.nodup
    simp at hd
    rcases hv.openTip.side with hh|hh <;> rw [hh,ne_eq,Sym2.eq_iff] <;> grind only
  have nr := M.external_request h A B D hxy hk wu hr hrk
  have ns := M.external_request h A B D hxy hk ww hs hsk
  have nt := M.external_request h A B D hxy hk hv.openTip ht (.of_out hv.2.1)
  have hrs := M.compatible_ends h wu ww hsk
  obtain ⟨_,hru⟩ := wu.classed
  obtain ⟨_,hsw⟩ := ww.classed
  obtain ⟨H,ho,hsub,hback,hu',hw',hk'⟩ := C.expose_separate_three h hru hsw hk hrs hrk hsk
  obtain ⟨h0,ht0⟩ := M.ready_off_chords h ho hsub (by simp [tri]) wu nr hu'
  obtain ⟨h1,ht1⟩ := M.ready_off_chords h ho hsub (by simp [book_sides]) hv.openTip nt
    (fun hm => hv.2.1 (hback hm))
  obtain ⟨h2,ht2⟩ := M.ready_off_chords h ho hsub (by simp [tri]) ww ns hw'
  obtain ⟨_,hq⟩ := Prepared.chordPath M.nodup h0 ht0 h1 ht1 h2 ht2 hvu.symm
  exact M.free_path_score h ho hsub hxy hk' hq

theorem all_xy (hxy : s(x,y) ∈ G.edgeSet) (hk : C.Tag s(x,y) k) : False := by
  rcases B.long_side h M.bcz with hb|hc
  · exact M.all_chord_path h hinj L A B D hxy hk hb
  rw [Sym2.eq_swap] at hxy hk
  exact M.swapBC.all_chord_path h hinj L D.flip B.flip A.flip hxy hk hc

/-- For every allowed triple of local lists, three simultaneous
omissions exclude every chord, exterior or in a block. -/
theorem no_all_chord (hc : ¬ C.NoChords x y z) : False := by
  apply hc
  intro e he hg k hk
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact M.all_xy h hinj L A B D hg hk
  · exact M.swapAB.all_xy h hinj L A.flip D.flip B.flip hg hk
  · exact M.spin.all_xy h hinj L D A B hg hk

end ThreeFrame
end Tuza.ColorPlan

import Tuza.NonbaseTwoChords

/-! # Three omissions with a chord and no medium singles (§5)

Use xy and three witnesses on the remaining path. Each witness avoids
the request on xy. If one were internal, it would provide a second
separately exposable chord, already ruled out by the two-chord exchange.
-/

namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} {k : Sym2 V}
    (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (A : C.NonbasePair a b x) (B : C.NonbasePair b c z) (D : C.NonbasePair c a y)

include M h A D

theorem nonbase_chord_path (hxy : s(x, y) ∈ G.edgeSet) (hk : C.Tag s(x, y) k)
    (hb : Two (C.HasBasicTip b z)) : False := by
  obtain ⟨u,r,wu,hr,hrk⟩ := A.end_off_chord h M.abx hxy
  obtain ⟨w,s,ww,hs,hsk⟩ := D.flip.end_off_chord h M.acy
    (show s(y, x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxy)
  rw [Sym2.eq_swap (a := y) (b := x)] at hs hsk
  obtain ⟨v,⟨t,hv⟩,hvu⟩ := hb.avoid u
  have ht : t ≠ s(x, y) := by
    have hd := M.nodup
    simp at hd
    rcases hv.openTip.side with hh|hh <;> rw [hh,ne_eq,Sym2.eq_iff] <;> grind only
  have nr := M.off_chord_request h A D hxy hk wu hr hrk
  have ns := M.off_chord_request h A D hxy hk ww hs hsk
  have nt := M.off_chord_request h A D hxy hk hv.openTip ht (.of_out hv.2.1)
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

include B

theorem nonbase_xy (hxy : s(x, y) ∈ G.edgeSet) (hk : C.Tag s(x, y) k) : False := by
  rcases B.long_side h M.bcz with hb|hc
  · exact M.nonbase_chord_path h A D hxy hk hb
  rw [Sym2.eq_swap] at hxy hk
  exact M.swapBC.nonbase_chord_path h D.flip A.flip hxy hk hc

/-- This covers ordinary strong singles, fans, and reserve-strong
singles, for every combination of exterior and block chords. -/
theorem no_nonbase_chord (hc : ¬ C.NoChords x y z) : False := by
  apply hc
  intro e he hg k hk
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact M.nonbase_xy h A B D hg hk
  · exact M.swapAB.nonbase_xy h A.flip D.flip B.flip hg hk
  · exact M.spin.nonbase_xy h D A B hg hk

end Tuza.ColorPlan.ThreeFrame

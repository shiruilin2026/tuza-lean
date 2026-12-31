import Tuza.NonbaseEnd

/-! # Two separately exposable chords for nonbase pairs (§5)

If xy and xz can both be exposed, choose on cy away from the request
on xy. The chosen witness cannot share a block with xz. For the
remaining case, any end requests away from xy are mutually compatible.
-/

namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u v : V} {r s k l : Sym2 V}
    (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
include M h

/-- A block carrying the end witness on cy and touching x would
contain xy, since c cannot share a block with another frame vertex. -/
theorem endpoint_off_x (wv : C.OpenTip c y v s) (hsy : C.Separate s s(x, y))
    {i : PageGroup (Sym2 V)} (hi : i ∈ C.B) (hs : s ∈ C.zone i) (hx : OnGroup i x) :
    False := by
  have hd := M.nodup
  simp at hd
  rcases wv.meets_demand hs with hc|hy
  · have := M.terminal_block h.feasible hi (by simp) (by simp) hc hx
    grind only
  exact hsy _ hi hs (edge_in_zone h.feasible hi hx hy (by grind only))

theorem compatible_ends (wu : C.OpenTip b x u r) (wv : C.OpenTip c y v s)
    (hsy : C.Separate s s(x, y)) : C.Separate r s := by
  intro i hi hr hs
  rcases wu.meets_demand hr with hb|hx
  · have hd := M.nodup
    simp at hd
    rcases wv.meets_demand hs with hc|hy
    · have := M.terminal_block h.feasible hi (by simp) (by simp) hb hc
      grind only
    · have := M.terminal_block h.feasible hi (by simp) (by simp) hb hy
      grind only
  exact M.endpoint_off_x h wv hsy hi hs hx

theorem nonbase_two_chords (D : C.NonbasePair c a y)
    (hxy : s(x, y) ∈ G.edgeSet) (ht : C.Tag s(x, y) k)
    (hxz : s(x, z) ∈ G.edgeSet) (ht' : C.Tag s(x, z) l)
    (hsep : C.Separate s(x, z) s(x, y)) : False := by
  obtain ⟨v,s,wv,hs,hsy⟩ := D.flip.end_off_chord h M.acy
    (show s(y, x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxy)
  rw [Sym2.eq_swap (a := y) (b := x)] at hs hsy
  have hsx : C.Separate s s(x, z) := by
    intro i hi hsi hxzi
    exact M.endpoint_off_x h wv hsy hi hsi (zone_on hxzi (by simp))
  obtain ⟨_,hv⟩ := wv.classed
  obtain ⟨H,ho,hsub,_,hfree,hx,hy⟩ := C.expose_separate_three h hv ht' ht hsx hsy hsep
  exact M.free_pair_tip h ho hsub hxy hxz hy hx wv hs hfree

/-- Every different chord which can be exposed alongside xy gives
the two-internal-witness exchange. -/
theorem no_separate_chord (A : C.NonbasePair a b x) (D : C.NonbasePair c a y)
    (hxy : s(x, y) ∈ G.edgeSet) (ht : C.Tag s(x, y) k)
    (hr : r ∈ tri x y z) (he : r ∈ G.edgeSet) (hh : C.Tag r l)
    (hne : r ≠ s(x, y)) (hsep : C.Separate r s(x, y)) : False := by
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hr
  rcases hr.resolve_left hne with rfl|rfl
  · exact M.nonbase_two_chords h D hxy ht he hh hsep
  rw [Sym2.eq_swap (a := x) (b := y)] at hxy ht hsep
  exact M.swapBC.nonbase_two_chords h A.flip hxy ht he hh hsep

/-- An open contact avoiding the chord request has an external tip. -/
theorem off_chord_request (A : C.NonbasePair a b x) (D : C.NonbasePair c a y)
    (hxy : s(x, y) ∈ G.edgeSet) (ht : C.Tag s(x, y) k) {p q : V}
    (wu : C.OpenTip p q u r) (hne : r ≠ s(x, y)) (hsep : C.Separate r s(x, y)) :
    r ∉ tri x y z := by
  obtain ⟨_,hk⟩ := wu.classed
  have hedge : r ∈ G.edgeSet :=
    triangle_subset_edges G wu.triangle (by obtain ⟨_,_,hh⟩ := wu.edge; rw [hh]; simp)
  exact fun hm => M.no_separate_chord h A D hxy ht hm hedge hk hne hsep

end Tuza.ColorPlan.ThreeFrame

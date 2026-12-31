import Tuza.ThreeChordPair

/-! # Choosing a path after inserting one internal witness (§5)

For a block chord with no exterior chord, use basic witnesses on both
ends and a long middle demand. For a single exterior chord, the end
witnesses may each require a separate block exposure.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u v w : V} {r s k : Sym2 V} (h : IsOptimal (triangles G) F)

include h in
theorem OrdinaryPair.long_basic (A : C.OrdinaryPair a b x) (hs : {tri a b x} ∈ F) :
    Two (C.HasBasicTip a x) ∨ Two (C.HasBasicTip b x) := by
  rcases A with A|⟨_,_,hb⟩|⟨_,_,ha⟩
  · exact (A.lists h hs).2.long
  · exact .inr hb
  · exact .inl ha

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (ho : IsOptimal (triangles G) H)
    (hsub : F \ C.B ⊆ H) (hback : occupied H ⊆ extended G F)
    (q : OuterEdge G F x y) (honly : C.OnlyXY x y z)

include M h

theorem ordinary_block_path (A : C.OrdinaryPair a b x) (B : C.OrdinaryPair b c z)
    (D : C.OrdinaryPair c a y) (hn : NoOuterChords G F x y z)
    (hxy : s(x, y) ∈ G.edgeSet) (ht : C.Tag s(x, y) k) : False := by
  obtain ⟨_,u,_,hu,_⟩ := A.basic_neighbors h M.abx
  obtain ⟨_,w,_,hw,_⟩ := D.flip.basic_neighbors h M.acy
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_tagged h ht
  rcases B.long_basic h M.bcz with hb|hc
  · obtain ⟨v,hv,hvu⟩ := hb.avoid u
    exact M.free_path h hn ho hsub hback hxy hfree hu hv hw hvu.symm
  obtain ⟨v,hv,hvw⟩ := hc.avoid w
  rw [Sym2.eq_swap] at hxy hfree
  exact M.swapBC.free_path h hn.swapBC ho hsub hback hxy hfree hw hv hu hvw.symm

include q in
/-- The end requests on bx and cy cannot belong to the same block.
A common block would contain a terminal and another frame point,
or contain the exterior chord xy. -/
theorem chord_ends_apart (wu : C.OpenTip b x u r) (ww : C.OpenTip c y w s)
    {i : PageGroup (Sym2 V)} (hi : i ∈ C.B) (hr : r ∈ C.zone i) (hs : s ∈ C.zone i) :
    False := by
  have meet {a b t : V} {e : Sym2 V} (w : C.OpenTip a b t e) (he : e ∈ C.zone i) :
      OnGroup i a ∨ OnGroup i b := by
    obtain ⟨_,_,heq⟩ := w.edge
    obtain ⟨l,hl,hle⟩ := tip_end (heq ▸ w.triangle) (w.ends heq).1 (w.ends heq).2
    have hli : OnGroup i l := zone_on he (by rw [hle]; simp)
    rcases Sym2.mem_iff.mp hl with rfl|rfl
    · exact .inl hli
    · exact .inr hli
  have hd := M.nodup
  simp at hd
  rcases meet wu hr with hb|hx <;> rcases meet ww hs with hc|hy
  · have := M.terminal_block h.feasible hi (by simp) (by simp) hb hc
    grind only
  · have := M.terminal_block h.feasible hi (by simp) (by simp) hb hy
    grind only
  · have := M.terminal_block h.feasible hi (by simp) (by simp) hc hx
    grind only
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hm := (h.feasible.valid i hiF).block_pair hic (C.closes i hi).1 hx hy
    (show G.Adj x y from q.1).ne
  exact q.2 (C.block_subset_extended hi hm)

include ho hsub honly in
theorem ready_only {l m : V} (he : s(l, m) ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (wu : C.OpenTip l m u r) (hr : r ≠ s(x, y)) (hfree : r ∉ occupied H) :
    AtDemand G H (tripleD a b c x y z) l m u ∧ u ∉ sixPoints a b c x y z := by
  obtain ⟨k,hk⟩ := wu.classed
  have hedge : r ∈ G.edgeSet :=
    triangle_subset_edges G wu.triangle (by obtain ⟨_,_,hh⟩ := wu.edge; rw [hh]; simp)
  exact M.ready_off_chords h ho hsub he wu (fun hm => hr (honly _ hm hedge _ hk)) hfree

include ho hsub hback honly in
theorem middle_only {l : V} (hl : l = b ∨ l = c) (hv : C.HasBasicTip l z v) :
    AtDemand G H (tripleD a b c x y z) l z v ∧ v ∉ sixPoints a b c x y z := by
  obtain ⟨r,wr⟩ := hv
  obtain ⟨_,_,heq⟩ := wr.openTip.edge
  have hout : v ∉ sixPoints a b c x y z := by
    have hh : s(l, z) = s(b, z) ∨ s(l, z) = s(c, z) := by
      rcases hl with rfl|rfl <;> simp
    simpa [sixPoints] using M.external_middle h.feasible honly hh (heq ▸ wr.1)
      (.inl ⟨wr.2.1,rfl⟩) (wr.openTip.ends heq).1 (wr.openTip.ends heq).2
  refine ⟨wr.openTip.ready ho.feasible hsub (M.deleted.trans hsub) inside hout ?_
    (fun hm => wr.2.1 (hback hm)),hout⟩
  rw [occupied_eq]
  rcases hl with rfl|rfl <;> simp [book_sides]

include q honly

/-- Exactly one exterior chord and no further loose chord. Expose both
ends simultaneously, then fit one middle demand beside its neighbor. -/
theorem outer_ends_path (wu : C.OpenTip b x u r) (hr : r ≠ s(x, y))
    (ww : C.OpenTip c y w s) (hs : s ≠ s(x, y))
    (hlong : Two (C.HasBasicTip b z)) : False := by
  have hR (i) (hi : i ∈ C.B) : (({r,s} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have hn := M.chord_ends_apart h q wu ww hi
    refine card_le_one.mpr ?_
    intro d hd e he
    simp only [mem_inter,mem_insert,mem_singleton] at hd he
    grind only
  obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_sparse h hR
  obtain ⟨_,hru⟩ := wu.classed
  obtain ⟨_,hsw⟩ := ww.classed
  obtain ⟨h0,ht0⟩ := M.ready_only h ho hsub honly (by simp [tri]) wu hr
    (hout _ (by simp) (C.tag_out h.feasible hru))
  obtain ⟨h2,ht2⟩ := M.ready_only h ho hsub honly (by simp [tri]) ww hs
    (hout _ (by simp) (C.tag_out h.feasible hsw))
  have hfree (hm : s(x, y) ∈ occupied H) := q.2 (hback hm)
  obtain ⟨v,hv,hvu⟩ := hlong.avoid u
  obtain ⟨h1,ht1⟩ := M.middle_only h ho hsub hback honly (.inl rfl) hv
  obtain ⟨_,hq⟩ := Prepared.chordPath M.nodup h0 ht0 h1 ht1 h2 ht2 hvu.symm
  exact M.free_path_score h ho hsub q.1 hfree hq

theorem ordinary_only_xy (A : C.OrdinaryPair a b x) (B : C.OrdinaryPair b c z)
    (D : C.OrdinaryPair c a y) : False := by
  obtain ⟨u,r,wu,hr⟩ := A.off_outer h M.abx q
  obtain ⟨w,s,ww,hs⟩ := D.flip.off_outer h M.acy q.flip
  rcases B.long_basic h M.bcz with hb|hc
  · exact M.outer_ends_path h q honly wu hr ww (by rw [Sym2.eq_swap]; exact hs) hb
  have hyx : C.OnlyXY y x z := by
    unfold OnlyXY
    rw [tri_swap,Sym2.eq_swap (a := y) (b := x)]
    exact honly
  exact M.swapBC.outer_ends_path h q.flip hyx ww hs wu (by rw [Sym2.eq_swap]; exact hr) hc

end ThreeFrame
end Tuza.ColorPlan

import Tuza.PairCrossMarks

/-! # Exposing witnesses for the two-omission exchange (§5)

A path uses at most one request per block. On an exterior chord, requests
at the two ends cannot use the same block, since that would put one of
the cross pairs, the chord or the ordinary spoke in a block.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E R : Finset (Sym2 V)} {a b c x y u v t : V} {r s k : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hc : C.NoCross b c x y) (hn : C.PairClear b c x y)
    (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
include M h

include hn ho hsub in
theorem no_freed_path (hp : PathFour (C.FreedTip H b x) (C.FreedTip H a x)
    (C.FreedTip H a y) (C.FreedTip H c y)) : False := by
  let p (r : Sym2 V) := r ∉ occupied H ∧ ∃ k, C.Tag r k
  have hc : C.NoCross b c x y := by
    intro r hr
    exact hn r (by simp at hr ⊢; tauto)
  have hxy (he : s(x, y) ∈ G.edgeSet) (hr : p s(x, y)) : False := by
    obtain ⟨k,hk⟩ := hr.2
    exact hn _ (by simp) he k hk
  have free {l m t} (w : C.FreedTip H l m t) : C.AllowedTip p l m t := by
    obtain ⟨r,hw,hr⟩ := w
    exact ⟨r,hw,hr,hw.classed⟩
  obtain ⟨u,v,w,t,h0,h1,h2,h3,hadj⟩ := hp
  exact M.exposed_path h.feasible hc ho hsub (p := p) (fun _ hr => hr.1) hxy
    ⟨u,v,w,t,free h0,free h1,free h2,free h3,hadj⟩

include hn in
theorem no_sparse_path (hR : ∀ i ∈ C.B, (R ∩ C.zone i).card ≤ 1)
    (hp : PathFour (C.TipsIn R b x) (C.TipsIn R a x)
      (C.TipsIn R a y) (C.TipsIn R c y)) : False := by
  obtain ⟨H,ho,hsub,he,hout⟩ := C.expose_sparse h hR
  have free {l m t} (w : C.TipsIn R l m t) : C.FreedTip H l m t := by
    rcases w with w|⟨r,hr,hw⟩
    · exact w.freed_of_subset he
    obtain ⟨k,hk⟩ := hw.classed
    exact ⟨r,hw,hout _ hr (C.tag_out h.feasible hk)⟩
  obtain ⟨u,v,w,t,h0,h1,h2,h3,hadj⟩ := hp
  exact M.no_freed_path h hn ho hsub ⟨u,v,w,t,free h0,free h1,free h2,free h3,hadj⟩

include hc ho hsub in
/-- The two exposed end witnesses need not be basic. -/
theorem chord_open (hxy : s(x, y) ∈ G.edgeSet) (hfree : s(x, y) ∉ occupied H)
    (wu : C.OpenTip b x u r) (hr : r ≠ s(x, y)) (hr' : r ∉ occupied H)
    (wv : C.OpenTip c y v s) (hs : s ≠ s(x, y)) (hs' : s ∉ occupied H) : False := by
  let p (r : Sym2 V) := r ≠ s(x, y) ∧ r ∉ occupied H
  have hn : s(x, y) ∈ G.edgeSet → ¬ p s(x, y) := fun _ hm => hm.1 rfl
  obtain ⟨w₀,h₀⟩ := M.ready h.feasible hc ho hsub (p := p) (fun _ hh => hh.2) hn
    (by simp [tri]) (show C.AllowedTip p b x u from ⟨r,wu,hr,hr'⟩)
  obtain ⟨w₃,h₃⟩ := M.ready h.feasible hc ho hsub (p := p) (fun _ hh => hh.2) hn
    (by simp [tri]) (show C.AllowedTip p c y v from ⟨s,wv,hs,hs'⟩)
  obtain ⟨_,hq⟩ := Prepared.chordEnds M.nodup w₀ h₀ w₃ h₃
  exact M.chord_prepared ho hsub (M.chord_triangle h.feasible hxy) hfree hq

include hc

/-- A chord in a block can be exposed without losing either basic end. -/
theorem block_chord (hxy : s(x, y) ∈ G.edgeSet) (ht : C.Tag s(x, y) k)
    (he : s(x, y) ∈ extended G F) (hu : C.HasBasicTip b x u) (hv : C.HasBasicTip c y v) :
    False := by
  obtain ⟨H,ho,hsub,hext,hfree⟩ := C.expose_tagged h ht
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hv
  exact M.chord_open h hc ho hsub hxy hfree hr.openTip
    (fun hh => hr.2.1 (hh.symm ▸ he)) (fun hm => hr.2.1 (hext hm)) hs.openTip
    (fun hh => hs.2.1 (hh.symm ▸ he)) (fun hm => hs.2.1 (hext hm))

theorem outer_separate (q : OuterEdge G F x y) (wu : C.OpenTip b x u r)
    (wv : C.OpenTip c y v s) {i : PageGroup (Sym2 V)} (hi : i ∈ C.B)
    (hr : r ∈ C.zone i) (hs : s ∈ C.zone i) : False := by
  have meet {a b t : V} {e : Sym2 V} (w : C.OpenTip a b t e) (he : e ∈ C.zone i) :
      ∃ z ∈ s(a, b), OnGroup i z := by
    obtain ⟨_,_,heq⟩ := w.edge
    obtain ⟨z,hz,hze⟩ := tip_end (heq ▸ w.triangle) (w.ends heq).1 (w.ends heq).2
    exact ⟨z,hz,zone_on he (by rw [hze]; simp)⟩
  obtain ⟨p,hp,hpi⟩ := meet wu hr
  obtain ⟨t,ht,hti⟩ := meet wv hs
  have hd := M.nodup
  simp at hd
  rw [Sym2.mem_iff] at hp ht
  have hne : p ≠ t := by grind only
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hv := h.feasible.valid i hiF
  have hm := hv.block_pair hic (C.closes i hi).1 hpi hti hne
  have hedge := hv.block_edge (C.closes i hi).1 hm
  have hr : C.Tag s(p, t) (C.extra i) := .inr ⟨i,hi,rfl,hm⟩
  have hl := M.internal_pair h.feasible (by simp; tauto) (by simp; tauto) hedge hr
  rw [mem_insert,mem_insert,mem_singleton] at hl
  rcases hl with he|he|he
  · exact hc _ (by simp [he]) hedge _ hr
  · exact hc _ (by simp [he]) hedge _ hr
  · exact q.2 (he ▸ C.block_subset_extended hi hm)

/-- With an exterior chord, both ends may require a marked reserve. -/
theorem outer_open (q : OuterEdge G F x y)
    (wu : C.OpenTip b x u r) (hr : r ≠ s(x, y))
    (wv : C.OpenTip c y v s) (hs : s ≠ s(x, y)) : False := by
  have hR (i) (hi : i ∈ C.B) : (({r,s} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have hn := M.outer_separate h hc q wu wv hi
    refine card_le_one.mpr ?_
    intro d hd e he
    simp only [mem_inter,mem_insert,mem_singleton] at hd he
    grind only
  obtain ⟨H,ho,hsub,he,hout⟩ := C.expose_sparse h hR
  obtain ⟨_,hru⟩ := wu.classed
  obtain ⟨_,hsv⟩ := wv.classed
  exact M.chord_open h hc ho hsub q.1 (fun hm => q.2 (he hm))
    wu hr (hout _ (by simp) (C.tag_out h.feasible hru))
    wv hs (hout _ (by simp) (C.tag_out h.feasible hsv))

end Tuza.ColorPlan.PairFrame

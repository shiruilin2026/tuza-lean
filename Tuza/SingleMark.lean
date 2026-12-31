import Tuza.FanGap
import Tuza.CycleExchange

/-!
# Exposing marks together with basic witnesses (§5)

Orient each block to omit its requested edge, when there is one.
All new edges lie in the old extended support, so every basic witness
remains available. Requests can include unmarked block edges such as
a chord, provided no block receives two different requests.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E R : Finset (Sym2 V)}
    {i j : PageGroup (Sym2 V)} {r s k l : Sym2 V} {a b c x y z u v w : V}

/-- One selected edge per block can be exposed without occupying an
exterior edge. The ordinary family is unchanged. -/
theorem expose_sparse (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hR : ∀ i ∈ C.B, (R ∩ C.zone i).card ≤ 1) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      ∀ r ∈ R, r ∉ occupied (F \ C.B) → r ∉ occupied H := by
  have local_choice (i) (hi : i ∈ C.B) :
      ∃ j, ValidGroup (triangles G) j ∧ j.card = 2 ∧
        support j ⊆ insert (C.extra i) (support i) ∧ Disjoint (support j) R ∧
        Disjoint (fixedEdges j) ∅ := by
    obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
    have hv := h.feasible.valid i hiF
    have hz : C.zone i = insert (C.extra i) (support i) := by rw [zone,ite_eq_left hi]
    by_cases hn : Disjoint (C.zone i) R
    · rw [hz] at hn
      exact ⟨i,hv,hic,subset_insert _ _,hn.mono_left (subset_insert _ _),by simp⟩
    obtain ⟨r,hri,hr⟩ := not_disjoint_iff.mp hn
    obtain ⟨j,hj,hjc,hsub,hout,_⟩ := hv.omit_opposite hic (C.closes i hi).1 (hz ▸ hri)
    refine ⟨j,hj,hjc,hsub,disjoint_left.mpr ?_,by simp⟩
    intro s hsj hs
    have hsi : s ∈ C.zone i := hz.symm ▸ hsub hsj
    have heq := card_le_one.mp (hR i hi) _ (mem_inter.mpr ⟨hs,hsi⟩) _
      (mem_inter.mpr ⟨hr,hri⟩)
    exact hout (heq ▸ hsj)
  obtain ⟨H,ho,hsub,hback,_,htrack⟩ := C.orient_tracked h local_choice
  refine ⟨H,ho,hsub,?_,fun r hr hn ho => hn (hback _ hr ho)⟩
  intro e he
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp he
  rcases htrack j hj with hjo|⟨i,hi,hji⟩
  · exact mem_union_left _ (support_subset_occupied (mem_sdiff.mp hjo).1 hej)
  · exact C.block_subset_extended hi (hji hej)

theorem HasBasicTip.freed_of_subset (ht : C.HasBasicTip a x u) (hs : occupied H ⊆ extended G F) :
    C.FreedTip H a x u := by
  obtain ⟨k,hk⟩ := ht
  exact ⟨k,hk.openTip,fun hm => hk.2.1 (hs hm)⟩

/-- In particular a tagged chord can be exposed while preserving all
basic tips, even if its block edge is an input. -/
theorem expose_tagged (C : ColorPlan G F) (h : IsOptimal (triangles G) F) (hr : C.Tag r k) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      r ∉ occupied H := by
  obtain ⟨H,ho,hsub,he,hout⟩ := C.expose_sparse h (R := {r})
    (fun _ _ => (card_le_card inter_subset_left).trans (card_singleton r).le)
  exact ⟨H,ho,hsub,he,hout _ (mem_singleton_self r) (C.tag_out h.feasible hr)⟩

theorem HasMarkedTip.expose (hm : C.HasMarkedTip a x u) (h : IsOptimal (triangles G) F) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ a x u, C.HasBasicTip a x u → C.FreedTip H a x u) ∧ C.FreedTip H a x u := by
  obtain ⟨r,_,hw⟩ := hm
  obtain ⟨_,hr⟩ := hw.classed
  obtain ⟨H,ho,hsub,he,hout⟩ := C.expose_tagged h hr
  exact ⟨H,ho,hsub,fun _ _ _ hb => hb.freed_of_subset he,r,hw,hout⟩

theorem expose_two_blocks (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hi : i ∈ C.B) (hj : j ∈ C.B) (hne : i ≠ j)
    (hr : r ∈ C.zone i) (hs : s ∈ C.zone j) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      r ∉ occupied H ∧ s ∉ occupied H := by
  have hR (b) (hb : b ∈ C.B) : (({r,s} : Finset _) ∩ C.zone b).card ≤ 1 := by
    have hn (hbr : r ∈ C.zone b) (hbs : s ∈ C.zone b) : False :=
      hne ((zone_owner h.feasible (mem_filter.mp (C.sub hi)).1
        (mem_filter.mp (C.sub hb)).1 hr hbr).trans
        (zone_owner h.feasible (mem_filter.mp (C.sub hb)).1 (mem_filter.mp (C.sub hj)).1 hbs hs))
    refine card_le_one.mpr ?_
    intro x hx y hy
    simp only [mem_inter,mem_insert,mem_singleton] at hx hy
    grind only
  obtain ⟨H,ho,hsub,he,hout⟩ := C.expose_sparse h hR
  rw [zone,ite_eq_left hi] at hr
  rw [zone,ite_eq_left hj] at hs
  exact ⟨H,ho,hsub,he,hout _ (by simp) (C.tag_out h.feasible
      (l' := C.extra i) (.inr ⟨i,hi,rfl,hr⟩)),
    hout _ (by simp) (C.tag_out h.feasible (l' := C.extra j) (.inr ⟨j,hj,rfl,hs⟩))⟩

/-- The two marks need only belong to different blocks. -/
theorem expose_two_tips (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hi : i ∈ C.B) (hj : j ∈ C.B) (hne : i ≠ j)
    (hr : r ∈ C.zone i) (hs : s ∈ C.zone j)
    (hu : C.OpenTip a x u r) (hv : C.OpenTip b y v s) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ a x u, C.HasBasicTip a x u → C.FreedTip H a x u) ∧
      C.FreedTip H a x u ∧ C.FreedTip H b y v := by
  obtain ⟨H,ho,hsub,he,hr',hs'⟩ := C.expose_two_blocks h hi hj hne hr hs
  exact ⟨H,ho,hsub,fun _ _ _ hb => hb.freed_of_subset he,⟨r,hu,hr'⟩,s,hv,hs'⟩

/-- Basic tips together with witnesses using a prescribed set of
tagged edges. -/
def TipsIn (C : ColorPlan G F) (R : Finset (Sym2 V)) (a x u : V) : Prop :=
  C.HasBasicTip a x u ∨ ∃ r ∈ R, C.OpenTip a x u r

/-- Add just one prescribed tip on one demand, without restricting its
position on the cycle. -/
def WithTip (C : ColorPlan G F) (b y v a x u : V) : Prop :=
  C.HasBasicTip a x u ∨ (a = b ∧ x = y ∧ u = v)

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (hn : C.NoChords x y z)
include M h hn

/-- Any number of marks, with at most one requested edge per block. -/
theorem no_sparse_cycle (hR : ∀ i ∈ C.B, (R ∩ C.zone i).card ≤ 1)
    (hcy : CycleSix (C.TipsIn R a x) (C.TipsIn R b x) (C.TipsIn R b z)
      (C.TipsIn R c z) (C.TipsIn R c y) (C.TipsIn R a y)) : False := by
  obtain ⟨H,ho,hsub,he,hout⟩ := C.expose_sparse h hR
  have free {l m t} (w : C.TipsIn R l m t) : C.FreedTip H l m t := by
    rcases w with w | ⟨r,hr,hw⟩
    · exact w.freed_of_subset he
    obtain ⟨k,hk⟩ := hw.classed
    exact ⟨r,hw,hout _ hr (C.tag_out h.feasible hk)⟩
  obtain ⟨u,v,w,p,q,t,w0,w1,w2,w3,w4,w5,hadj⟩ := hcy
  exact M.no_freed_cycle h hn ho hsub
    ⟨u,v,w,p,q,t,free w0,free w1,free w2,free w3,free w4,free w5,hadj⟩

/-- Five basic choices and one marked witness in any position suffice. -/
theorem no_single_mark {l m t : V} (hm : C.HasMarkedTip l m t)
    (hcy : CycleSix (C.WithTip l m t a x) (C.WithTip l m t b x) (C.WithTip l m t b z)
      (C.WithTip l m t c z) (C.WithTip l m t c y) (C.WithTip l m t a y)) : False := by
  obtain ⟨H,ho,hsub,hb,hf⟩ := hm.expose h
  have free {a x u} (w : C.WithTip l m t a x u) : C.FreedTip H a x u := by
    rcases w with w|⟨rfl,rfl,rfl⟩
    · exact hb _ _ _ w
    · exact hf
  obtain ⟨u,v,w,p,q,t',w0,w1,w2,w3,w4,w5,hadj⟩ := hcy
  exact M.no_freed_cycle h hn ho hsub
    ⟨u,v,w,p,q,t',free w0,free w1,free w2,free w3,free w4,free w5,hadj⟩

/-- The special case starting the cycle at the marked contact. -/
theorem no_mark_first
    (hcy : CycleSix (C.HasMarkedTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  obtain ⟨u,v,w,p,q,t,hm,w1,w2,w3,w4,w5,hadj⟩ := hcy
  exact M.no_single_mark h hn hm ⟨u,v,w,p,q,t,.inr ⟨rfl,rfl,rfl⟩,
    .inl w1,.inl w2,.inl w3,.inl w4,.inl w5,hadj⟩

/-- In an ordinary gap with one short basic list and a marked reserve,
the earlier tip selection gives an actual contradiction. The short
demand can face either of the two neighboring fans. -/
theorem no_marked_gap (L : C.OmittedSet E) (A : C.BasicPair a b x) (B : C.BasicPair b c z)
    (hd : ((∃ u, C.HasBasicTip c y u) ∧ (∃ i, C.MarkedReserve s(c,y) i) ∧ Two (C.HasBasicTip a y)) ∨
      ((∃ u, C.HasBasicTip a y u) ∧ (∃ i, C.MarkedReserve s(a,y) i) ∧ Two (C.HasBasicTip c y))) :
    False := by
  have ha := A.lists h M.abx
  have hb := B.lists h M.bcz
  rcases hd with ⟨⟨u,hu⟩,⟨i,hi⟩,hq⟩|⟨⟨u,hu⟩,⟨i,hi⟩,hq⟩
  · obtain ⟨w,hw⟩ := hi.tip
    have hs : {tri c a y} ∈ F := by rw [tri_swap]; exact M.acy
    obtain ⟨l,m,n,p,q,t,w0,w1,w2,w3,w4,w5,hadj⟩ :=
      M.tip_cycle L ha hb (.marked h hs hu hw hq)
    refine M.no_single_mark h hn hw ⟨l,m,n,p,q,t,.inl w0,.inl w1,.inl w2,.inl w3,
      ?_,.inl w5,hadj⟩
    exact w4.imp_right fun he => ⟨rfl,rfl,he⟩
  · obtain ⟨w,hw⟩ := hi.tip
    obtain ⟨l,m,n,p,q,t,w0,w1,w2,w3,w4,w5,hadj⟩ :=
      M.tip_cycle L ha hb (DemandLists.marked h M.acy hu hw hq).swap
    refine M.no_single_mark h hn hw ⟨l,m,n,p,q,t,.inl w0,.inl w1,.inl w2,.inl w3,
      .inl w4,?_,hadj⟩
    exact w5.imp_right fun he => ⟨rfl,rfl,he⟩

end ThreeFrame
end Tuza.ColorPlan

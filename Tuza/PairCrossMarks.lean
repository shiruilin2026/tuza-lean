import Tuza.PairCrossLimits

/-! # One marked reserve beside a loose cross pair (§5)

Expose the selected reserve while preserving every basic witness. The
internal contact cyx retains its partner xy. At bx and ax a mark can
replace either basic choice because its tip is absent from both basic
lists of the single.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V} {k l : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)
    (hbx : Two (C.HasBasicTip b x)) (hax : Two (C.HasBasicTip a x))

include M in
theorem freed_cyx (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hback : occupied H ⊆ extended G F) (hw : C.BasicKey s(c, y) s(c, x)) :
    AtDemand G H (pairGroups a b c x y) c y x := by
  have hn := M.nodup
  simp at hn
  obtain ⟨hxy,ht⟩ := M.xy_partner hw
  obtain ⟨hxy,hnb⟩ := mem_sdiff.mp hxy
  have hfree : s(c, x) ∉ occupied H := fun hm => hw.1 (hback hm)
  have hd := Subset.trans M.removed_sub hsub
  have hcy : s(c, y) ∈ occupied (pairGroups a b c x y) := by rw [removed_support]; simp [tri]
  have hout : s(x, y) ∉ occupied (pairGroups a b c x y) := by
    simp only [removed_support,tri_edges,mem_union,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  have hbase : s(x, y) ∉ bases H := by
    intro hm
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hxy
    obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hm
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    obtain rfl := ho.owner (hsub hi) hj hfi (fixed_subset _ hfj)
    exact hnb (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hi,hjc⟩,hfj⟩)
  refine ⟨ht,?_,?_⟩
  · rw [tri_edges,Sym2.eq_swap (a := y) (b := x)]
    exact ho.external_partner hd hcy (occupied_mono hsub hxy) hbase hout hfree
  · intro d hdt hdd
    rw [tri_edges,Sym2.eq_swap (a := y) (b := x),mem_insert,mem_insert,mem_singleton] at hdt
    rcases hdt with rfl|rfl|rfl
    · rfl
    · contradiction
    · exact hfree.elim (occupied_mono hd hdd)

include M h hinj L hcx hr

/-- Two loose cross pairs would force a fan on abx with the wrong
paired key on its short demand bx. -/
theorem no_second_cross (hby : s(b, y) ∈ G.edgeSet) (l : Sym2 V) :
    ¬ C.Tag s(b, y) l := by
  intro ht
  have hd := M.nodup
  simp at hd
  obtain ⟨hby',hax'⟩ := M.swap.right_fan h hinj L hby ht
  have hS := (h.feasible.valid _ M.acy).subset (mem_singleton_self _)
  have hay : G.Adj a y := triangle_subset_edges G hS (tip_edge _ _ _)
  have haby := triangle_mem G
    (triangle_subset_edges G M.abc (by simp [tri] : s(a, b) ∈ _)) hby hay.symm
  rw [book_sides] at haby
  have hab := L.single_partner_key h hinj M.ab M.acy (tip_edge _ _ _) haby ht
  rw [← C.exterior_tag ht hab.1] at hab
  have hb := (M.cross_tips h hinj L hcx hr).2.basic
  have heq := (C.fan_short h M.abx (tip_edge _ _ _) (by simp [tri]) (by simp [tri])
    (by rw [ne_eq,Sym2.eq_iff]; grind only) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    (by rw [ne_eq,Sym2.eq_iff]; grind only) hax'.basic_keys hab hby' hb.any).1
  rw [Sym2.eq_iff] at heq
  grind only

theorem sole_cross {i j w : V} {r : Sym2 V}
    (he : s(i, j) ∈ tri a b x ∪ tri a c y) (wr : C.OpenTip i j w r)
    (hm : w ∈ ({a,b,c,x,y} : Finset V)) : (w = c ∧ x ∈ s(i, j)) ∨ (w = x ∧ c ∈ s(i, j)) := by
  obtain ⟨l,hl⟩ := wr.classed
  obtain ⟨_,_,heq⟩ := wr.edge
  have ht := wr.triangle
  rw [heq] at ht
  have hri := M.internal_open h.feasible he wr hm
  rw [mem_insert,mem_insert,mem_singleton] at hri
  have hrc : r = s(c, x) := by
    rcases hri with hh|rfl|rfl
    · exact hh
    · exact False.elim (M.no_second_cross h hinj L hcx hr
        (triangle_subset_edges G ht (by simp)) _ hl)
    · have hxy := (M.xy_partner (M.right_fan h hinj L hcx hr).1).1
      exact False.elim (C.tag_out h.feasible hl (mem_sdiff.mp hxy).1)
  obtain ⟨p,hp,hpr⟩ := tip_end ht (wr.ends heq).1 (wr.ends heq).2
  have hh := hpr.symm.trans hrc
  rw [Sym2.eq_iff] at hh
  grind only

theorem cross_freed (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hback : occupied H ⊆ extended G F)
    (hu : C.FreedTip H b x u) (hv : C.FreedTip H a x v)
    (huc : u ≠ c) (hvc : v ≠ c) (huv : u ≠ v) : False := by
  obtain ⟨hw,hlong⟩ := M.right_fan h hinj L hcx hr
  have hd := M.nodup
  simp at hd
  obtain ⟨t,ht,htv,_⟩ := hlong.avoid v x
  have prep {i j w : V} (he : s(i, j) ∈ tri a b x ∪ tri a c y)
      (hfree : C.FreedTip H i j w) (hc : c ∉ s(i, j)) (hx : w ≠ c ∨ x ∉ s(i, j)) :
      AtDemand G H (pairGroups a b c x y) i j w ∧ w ∉ ({a,b,c,x,y} : Finset V) := by
    obtain ⟨r,wr,hrfree⟩ := hfree
    have hout : w ∉ ({a,b,c,x,y} : Finset V) := by
      intro hm
      rcases M.sole_cross h hinj L hcx hr he wr hm with hh|hh
      · exact hx.elim (fun hn => hn hh.1) (fun hn => hn hh.2)
      · exact hc hh.2
    exact ⟨wr.ready ho.feasible hsub (Subset.trans M.removed_sub hsub) removed_within hout
      (by rw [removed_support]; exact he) hrfree,hout⟩
  obtain ⟨h₀,t₀⟩ := prep (by simp [tri]) hu (by rw [Sym2.mem_iff]; grind only) (.inl huc)
  obtain ⟨h₁,t₁⟩ := prep (by simp [tri_edges]) hv (by rw [Sym2.mem_iff]; grind only) (.inl hvc)
  obtain ⟨h₂,t₂⟩ := prep (by simp [tri_edges]) (ht.freed_of_subset hback)
    (by rw [Sym2.mem_iff]; grind only) (.inr (by rw [Sym2.mem_iff]; grind only))
  obtain ⟨_,hq⟩ := M.cross_pack h₀ t₀ h₁ t₁ h₂ t₂ (M.freed_cyx ho.feasible hsub hback hw)
    huv htv.symm
  exact M.contradiction_of_prepared ho hsub hq

/-- A marked option on either demand suffices, including the identical
two-element list case. -/
theorem no_cross_mark (hm : (C.HasMarkedTip a x t ∧ Two (C.HasBasicTip b x)) ∨
    (C.HasMarkedTip b x t ∧ Two (C.HasBasicTip a x))) : False := by
  obtain ⟨ha,hb⟩ := M.cross_tips h hinj L hcx hr
  have haxS := tip_edge a b x
  have hbxS : s(b, x) ∈ tri a b x := by simp [tri]
  rcases hm with ⟨hm,hbx⟩|⟨hm,hax⟩
  · obtain ⟨r,_,wr⟩ := id hm
    obtain ⟨u,hu,huc⟩ := hbx.avoid c
    obtain ⟨_,hk⟩ := wr.classed
    obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_tagged h hk
    refine M.cross_freed h hinj L hcx hr ho hsub hback (hu.freed_of_subset hback)
      ⟨r,wr,hout⟩ huc ?_ ?_
    · rintro rfl
      exact hm.not_basic h M.abx haxS haxS ⟨_,ha⟩
    · rintro rfl
      exact hm.not_basic h M.abx haxS hbxS hu
  · obtain ⟨r,_,wr⟩ := id hm
    obtain ⟨v,hv,hvc⟩ := hax.avoid c
    obtain ⟨_,hk⟩ := wr.classed
    obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_tagged h hk
    refine M.cross_freed h hinj L hcx hr ho hsub hback
      ⟨r,wr,hout⟩ (hv.freed_of_subset hback) ?_ hvc ?_
    · rintro rfl
      exact hm.not_basic h M.abx hbxS hbxS ⟨_,hb⟩
    · rintro rfl
      exact hm.not_basic h M.abx hbxS haxS hv

include hbx hax in
/-- A surviving ordinary double list would have to be an identical
pair, without marks and without a base at ax. -/
theorem cross_exact :
    (∃ t, t ≠ c ∧ (∀ v, C.HasBasicTip a x v ↔ v = c ∨ v = t) ∧
      (∀ v, C.HasBasicTip b x v ↔ v = c ∨ v = t)) ∧
    (¬ ∃ i, C.MarkedReserve s(a, x) i) ∧ (¬ ∃ i, C.MarkedReserve s(b, x) i) ∧
    (¬ ∃ l, C.BaseKey s(a, x) l) := by
  refine ⟨M.cross_lists h hinj L hcx hr hbx hax,?_,?_,?_⟩
  · rintro ⟨_,hh⟩
    obtain ⟨_,hm⟩ := hh.tip
    exact M.no_cross_mark h hinj L hcx hr (.inl ⟨hm,hbx⟩)
  · rintro ⟨_,hh⟩
    obtain ⟨_,hm⟩ := hh.tip
    exact M.no_cross_mark h hinj L hcx hr (.inr ⟨hm,hax⟩)
  · rintro ⟨_,hh⟩
    exact M.cross_no_base h hinj L hcx hr hh

end Tuza.ColorPlan.PairFrame

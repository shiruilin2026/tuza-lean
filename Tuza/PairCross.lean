import Tuza.PairExchange

/-! # Two omissions when cx is loose (§5)

A loose cx produces the paired basic contact on ac and hence the
second basic contact cyx on the short demand. The partner xy is
ordinary. When both left demands have two basic tips, by is not
loose. Thus cx is the only possible internal loose edge.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V} {e r k : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
include M h

theorem right_fan (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k) :
    C.BasicKey s(c, y) s(c, x) ∧ Three (C.HasBasicTip a y) := by
  have hd := M.nodup
  simp at hd
  have hS := (h.feasible.valid _ M.abx).subset (mem_singleton_self _)
  have hax : G.Adj a x := triangle_subset_edges G hS (tip_edge _ _ _)
  have ht := triangle_mem G (triangle_subset_edges G M.abc (tip_edge a b c)) hcx hax.symm
  rw [book_sides] at ht
  have hkey := L.single_partner_key h hinj M.ac M.abx (tip_edge _ _ _) ht hr
  have heq := C.exterior_tag hr hkey.1
  subst k
  obtain ⟨S,hs,hac,d,hdS,f,hfS,hdf,hda,hfa,hel⟩ := L.eligible _ M.ac
  have hsame := h.feasible.owner hs M.acy
    (by rw [support_singleton]; exact hac : s(a, c) ∈ support {S})
    (by rw [support_singleton]; simp [tri])
  obtain rfl := singleton_injective hsame
  rcases hel with hnone|⟨hl,l,hfl,hgl⟩
  · exact False.elim ((C.unused h hinj hs hdS hfS hac hdf hda hfa hnone) ⟨_,hkey.any⟩)
  have hlk := (C.fan_short h hs hdS hfS hac hdf hda hfa hl hfl hgl hkey.any).1
  subst l
  have hfy : f ≠ s(a, y) := by
    intro he
    obtain ⟨v,hvf,hvc⟩ := C.exterior_meets hfl.any hfl.1
    rw [he,Sym2.mem_iff] at hvf
    rw [Sym2.mem_iff] at hvc
    grind only
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hfS hdS
  have heq : f = s(c, y) := (hfS.resolve_left hfa).resolve_right hfy
  subst f
  have deq := (hdS.resolve_left hda).resolve_left hdf
  subst d
  exact ⟨hfl,hl.basic_tips hs (tip_edge _ _ _)⟩

theorem by_not_loose (hbx : Two (C.HasBasicTip b x)) (hax : Two (C.HasBasicTip a x))
    (hby : s(b, y) ∈ G.edgeSet) (l : Sym2 V) : ¬ C.Tag s(b, y) l := by
  intro hr
  have hd := M.nodup
  simp at hd
  have hS := (h.feasible.valid _ M.acy).subset (mem_singleton_self _)
  have hay : G.Adj a y := triangle_subset_edges G hS (tip_edge _ _ _)
  have ht := triangle_mem G
    (triangle_subset_edges G M.abc (by simp [tri] : s(a, b) ∈ _)) hby hay.symm
  rw [book_sides] at ht
  have hk : C.AnyKey s(a, b) l :=
    .inl ⟨_,C.single_nonbase h.feasible M.acy (tip_edge _ _ _),_,hr,ht⟩
  obtain ⟨i,j,hi,hj,hij⟩ := hax.basic_keys
  exact C.ordinary_unused h M.abx (by simp [tri]) (tip_edge _ _ _) (by simp [tri])
    (by rw [ne_eq,Sym2.eq_iff]; grind only) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    (by rw [ne_eq,Sym2.eq_iff]; grind only) hbx.basic_keys ⟨i,j,hi.plain,hj.plain,hij⟩ hk

omit h in
/-- The paired contact through cy uses the ordinary partner xy. -/
theorem xy_partner (hw : C.BasicKey s(c, y) s(c, x)) :
    s(x, y) ∈ occupied (F \ C.B) \ bases (F \ C.B) ∧ tri c y x ∈ triangles G := by
  have hd := M.nodup
  simp at hd
  obtain ⟨_,f,hf,ht⟩ := hw
  have hxy := triangle_ends ht (by simp : s(c, x) ∈ _) (by simp : s(c, y) ∈ _)
    (by simp : x ∈ _) (by simp : y ∈ _) (by grind only)
  rw [mem_insert,mem_insert,mem_singleton] at hxy
  have heq : s(x, y) = f := by
    refine (hxy.resolve_left ?_).resolve_right ?_ <;> rw [Sym2.eq_iff] <;> grind only
  subst f
  exact ⟨hf,by rw [tri_edges,Sym2.eq_swap (a := y) (b := x)]; exact ht⟩

theorem cross_internal (hbx : Two (C.HasBasicTip b x)) (hax : Two (C.HasBasicTip a x))
    (hw : C.BasicKey s(c, y) s(c, x)) (he : s(u, v) ∈ tri a b x ∪ tri a c y)
    (w : C.OpenTip u v t r) (hm : t ∈ ({a,b,c,x,y} : Finset V)) :
    (t = c ∧ x ∈ s(u, v)) ∨ (t = x ∧ c ∈ s(u, v)) := by
  obtain ⟨l,hr⟩ := w.classed
  obtain ⟨f,_,heq⟩ := w.edge
  have ht := w.triangle
  rw [heq] at ht
  have hri := M.internal_open h.feasible he w hm
  rw [mem_insert,mem_insert,mem_singleton] at hri
  have hrc : r = s(c, x) := by
    rcases hri with hh|rfl|rfl
    · exact hh
    · exact False.elim (M.by_not_loose h hbx hax (triangle_subset_edges G ht (by simp)) _ hr)
    · exact False.elim (C.tag_out h.feasible hr (mem_sdiff.mp (M.xy_partner hw).1).1)
  obtain ⟨p,hp,hpr⟩ := tip_end ht (w.ends heq).1 (w.ends heq).2
  have hh := hpr.symm.trans hrc
  rw [Sym2.eq_iff] at hh
  grind only

/-- The internal contact cyx has its partner xy outside both removed
singles, even though its tip x is not external. -/
theorem cross_contact (hw : C.BasicKey s(c, y) s(c, x)) :
    AtDemand G F (pairGroups a b c x y) c y x := by
  have hd := M.nodup
  simp at hd
  obtain ⟨hxy,ht⟩ := M.xy_partner hw
  obtain ⟨hxy,hnb⟩ := mem_sdiff.mp hxy
  have hfree : s(c, x) ∉ occupied F := fun hm => hw.1 (mem_union_left _ hm)
  have hsub : pairGroups a b c x y ⊆ F := Subset.trans M.removed_sub sdiff_subset
  have hcy : s(c, y) ∈ occupied (pairGroups a b c x y) := by rw [removed_support]; simp [tri]
  have hout : s(x, y) ∉ occupied (pairGroups a b c x y) := by
    simp only [removed_support,tri_edges,mem_union,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  have hn : s(x, y) ∉ bases F := by
    intro hm
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hxy
    obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hm
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    obtain rfl := h.feasible.owner (mem_sdiff.mp hi).1 hj hfi (fixed_subset _ hfj)
    exact hnb (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hi,hjc⟩,hfj⟩)
  refine ⟨ht,?_,?_⟩
  · rw [tri_edges,Sym2.eq_swap (a := y) (b := x)]
    exact h.feasible.external_partner hsub hcy (in_old_support hxy) hn hout hfree
  · intro d hdt hd'
    rw [tri_edges,Sym2.eq_swap (a := y) (b := x),mem_insert,mem_insert,mem_singleton] at hdt
    rcases hdt with rfl|rfl|rfl
    · rfl
    · contradiction
    · exact hfree.elim (occupied_mono hsub hd')

theorem cross_ready (hbx : Two (C.HasBasicTip b x)) (hax : Two (C.HasBasicTip a x))
    (hw : C.BasicKey s(c, y) s(c, x)) (he : s(u, v) ∈ tri a b x ∪ tri a c y)
    (w : C.HasBasicTip u v t) (hc : c ∉ s(u, v)) (hx : t ≠ c ∨ x ∉ s(u, v)) :
    AtDemand G F (pairGroups a b c x y) u v t ∧ t ∉ ({a,b,c,x,y} : Finset V) := by
  have hout : t ∉ ({a,b,c,x,y} : Finset V) := by
    intro hm
    obtain ⟨_,hk⟩ := w
    rcases M.cross_internal h hbx hax hw he hk.openTip hm with hu|hu
    · exact hx.elim (fun hn => hn hu.1) (fun hn => hn hu.2)
    · exact hc hu.2
  have hd : pairGroups a b c x y ⊆ F := Subset.trans M.removed_sub sdiff_subset
  exact ⟨w.ready h.feasible hd removed_within hout (by rw [removed_support]; exact he),hout⟩

end Tuza.ColorPlan.PairFrame

import Tuza.BaseRequests

/-! # Using one base option simultaneously with selected marks -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

/-- A base option compatible with all proposed marked requests. -/
def FundedBase (C : ColorPlan G F) (R : Finset (Sym2 V)) (a x u : V) : Prop :=
  ∃ d r, C.BaseOption a x u d r ∧ ∀ s ∈ R, C.InputOK d s ∧ C.Separate r s

/-- No exterior pair belongs to a block. -/
noncomputable def withOutside (G : SimpleGraph V) (F : GroupFamily (Sym2 V))
    (R : Finset (Sym2 V)) := R ∪ (univ \ extended G F)

theorem SparseRequests.outside (hs : C.SparseRequests R) :
    C.SparseRequests (withOutside G F R) := by
  intro i hi
  refine (card_le_card ?_).trans (hs i hi)
  intro r hr
  obtain ⟨hr,hri⟩ := mem_inter.mp hr
  refine mem_inter.mpr ⟨(mem_union.mp hr).resolve_right ?_,hri⟩
  rw [zone,ite_eq_left hi] at hri
  exact fun hm => (mem_sdiff.mp hm).2 (C.block_subset_extended hi hri)

theorem TipsIn.take (w : C.TipsIn R a x u) :
    ∃ s ∈ withOutside G F R, C.OpenTip a x u s := by
  rcases w with ⟨s,hs⟩|⟨s,hs,hw⟩
  · exact ⟨s,mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hs.2.1⟩),hs.openTip⟩
  · exact ⟨s,mem_union_left _ hs,hw⟩

include h in
theorem FundedBase.expose {S : Finset (Sym2 V)} (w : C.FundedBase R a x u)
    (hs : {S} ∈ F) (he : s(a,x) ∈ S) (hsp : C.SparseRequests R) (hr : R ⊆ C.marks) :
    ∃ H U d, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      (∀ s ∈ withOutside G F R, s ∉ occupied H ∧ d ≠ s) ∧
      BaseOpening G H U (tri a x u) s(a,x) d := by
  obtain ⟨d,r,wb,hc⟩ := w
  have compat (s) (hm : s ∈ withOutside G F R) : C.InputOK d s ∧ C.Separate r s := by
    rcases mem_union.mp hm with hm|hm
    · exact hc s hm
    have hx := (mem_sdiff.mp hm).2
    exact ⟨.outside hx,(Separate.of_out hx).flip⟩
  have hred (s) (hm : s ∈ withOutside G F R) : C.Red s := by
    rcases mem_union.mp hm with hm|hm
    · exact .inr (hr hm)
    exact .inl (mem_sdiff.mp hm).2
  obtain ⟨H,U,ho,hsub,hout,hb⟩ := wb.expose h hs he (mem_insert_self r (withOutside G F R))
    (hsp.outside.add fun s hm => (compat s hm).2)
    (by simp only [forall_mem_insert]; exact ⟨wb.red,hred⟩)
    (by simp only [forall_mem_insert]; exact ⟨wb.compatible h hs he,fun s hm => (compat s hm).1⟩)
  exact ⟨H,U,d,ho,hsub,fun s hm =>
    ⟨hout s (mem_insert_of_mem hm),fun hh => wb.off_red (hh.symm ▸ hred s hm)⟩,hb⟩

namespace ThreeFrame
include M h hn

theorem no_mixed_first (hsp : C.SparseRequests R) (hr : R ⊆ C.marks)
    (hcy : CycleSix (C.FundedBase R a x) (C.TipsIn R b x) (C.TipsIn R b z)
      (C.TipsIn R c z) (C.TipsIn R c y) (C.TipsIn R a y)) : False := by
  obtain ⟨v,u0,u1,u2,u3,u4,w,w0,w1,w2,w3,w4,hv0,h01,h12,h23,h34,h4v⟩ := hcy
  obtain ⟨H,U,d,ho,hsub,hout,Rb⟩ := w.expose h M.abx (tip_edge _ _ _) hsp hr
  have L := M.deleted_singles hsub
  have hdiff := M.nodup
  simp at hdiff
  have clean {e} (he : e ∈ occupied (tripleD a b c x y z)) (hne : e ≠ s(a,x)) :
      e ∉ tri a x v := fun hm => hne (Rb.only ho.feasible L he hm)
  have he0 : s(b,x) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨r0,hr0,t0⟩ := w0.take
  obtain ⟨h0,ht0⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides])
    (show C.FreedTip H b x u0 from ⟨r0,t0,(hout _ hr0).1⟩)
  have he1 : s(b,z) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨r1,hr1,t1⟩ := w1.take
  obtain ⟨h1,ht1⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides])
    (show C.FreedTip H b z u1 from ⟨r1,t1,(hout _ hr1).1⟩)
  have he2 : s(c,z) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨r2,hr2,t2⟩ := w2.take
  obtain ⟨h2,ht2⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides])
    (show C.FreedTip H c z u2 from ⟨r2,t2,(hout _ hr2).1⟩)
  have he3 : s(c,y) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨r3,hr3,t3⟩ := w3.take
  obtain ⟨h3,ht3⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides])
    (show C.FreedTip H c y u3 from ⟨r3,t3,(hout _ hr3).1⟩)
  have he4 : s(a,y) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨r4,hr4,t4⟩ := w4.take
  obtain ⟨h4,ht4⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides])
    (show C.FreedTip H a y u4 from ⟨r4,t4,(hout _ hr4).1⟩)
  have hw := Prepared.baseFirst M.nodup h0 ht0 h1 ht1 h2 ht2 h3 ht3 h4 ht4 h01 h12 h23 h34
    (clean he0 (by simp only [ne_eq,Sym2.eq_iff]; grind only)) hv0.symm
    (clean he1 (by simp only [ne_eq,Sym2.eq_iff]; grind only))
    (clean he2 (by simp only [ne_eq,Sym2.eq_iff]; grind only))
    (clean he3 (by simp only [ne_eq,Sym2.eq_iff]; grind only))
    (clean he4 (by simp only [ne_eq,Sym2.eq_iff]; grind only)) h4v
  refine Rb.trade ho L M.group_count M.abc central_in (by simp [occupied_eq,book_sides])
    (by simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff]; grind only) hw ?_
  simp only [biUnion_insert,id_eq,biUnion_empty,mem_union,notMem_empty,or_false]
  rintro (hm|hm|hm|hm|hm)
  · exact t4.repeated L hsub he4 Rb.off (hout _ hr4).2 hm
  · exact t3.repeated L hsub he3 Rb.off (hout _ hr3).2 hm
  · exact t2.repeated L hsub he2 Rb.off (hout _ hr2).2 hm
  · exact t1.repeated L hsub he1 Rb.off (hout _ hr1).2 hm
  · exact t0.repeated L hsub he0 Rb.off (hout _ hr0).2 hm

end ThreeFrame
end Tuza.ColorPlan

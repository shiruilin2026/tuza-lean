import Tuza.ScarceDuties
import Tuza.SharedTrade

/-! # Every full base witness targets an ordinary book

If the input is outside ordinary support, a block orientation omits
both the input and the mark. Rotating the source now costs nothing
and leaves a free attachment at the single.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


include h in
theorem SideBase.ord_input (A : C.SideBase S f g a d r) (hs : {S} ∈ F) :
    C.OrdinarySpoke d := by
  have hd := C.calls_free h.feasible A.call
  suffices d ∈ occupied (F \ C.B) by
    obtain ⟨i,hi,hd'⟩ := mem_biUnion.mp this
    have hc : i.card = 2 := by
      rcases h.feasible.valid _ (mem_sdiff.mp hi).1 with ⟨T,_,rfl⟩|⟨T,_,U,_,hne,_,rfl⟩
      · exact False.elim (hd (mem_biUnion.mpr ⟨_,hi,by simpa using hd'⟩))
      exact card_pair hne
    exact ⟨i,mem_filter.mpr ⟨hi,hc⟩,hd',hd⟩
  by_contra hn
  have hh (i) (hi : i ∈ C.B) : (({r,d} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have ht := A.separate h hs i hi
    apply card_le_one.mpr
    simp only [mem_inter,mem_insert,mem_singleton]
    grind only
  obtain ⟨H,ho,hsub,_,hout⟩ := C.expose_sparse h hh
  have hro := hout r (by simp) (C.red_out h.feasible A.red)
  have hdo := hout d (by simp) hn
  obtain ⟨i,hi,ha,hdi⟩ := A.call.source hsub
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  obtain ⟨j,hj,hc,_,ht,hfree⟩ := (ho.feasible.valid _ hi).turn hic hdi
  have h₃ := triangles_triple G
  have hdis : Disjoint (occupied {j}) (occupied (H \ {i})) := by
    rw [occupied_singleton]
    exact disjoint_left.mpr fun x hx hu => (mem_insert.mp (ht hx)).elim
      (fun he => hdo (in_old_support (he ▸ hu))) (fun hm =>
        disjoint_left.mp (ho.feasible.disjoint_rest hi) hm hu)
  have opt := ho.exchange_optimal h₃ (singleton_subset_iff.mpr hi) hj.feasible hdis hc (by simp)
  have hsi : {S} ∈ {j} ∪ (H \ {i}) :=
    mem_union_right _ (mem_sdiff.mpr ⟨hsub (C.single_ordinary hs),
      fun hh => by rw [← mem_singleton.mp hh] at hic; simp at hic⟩)
  have hnr : r ≠ d := fun hh => A.call.cannot_be_red (hh ▸ A.red)
  have hrest := opt.feasible.disjoint_rest hsi
  rw [support_singleton] at hrest
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (opt.no_attachment h₃ A.triangle hsi (by
    have ho := A.contact.out h.feasible hs
    rw [insert_inter_of_mem A.edge,insert_inter_of_notMem ho.1,singleton_inter_of_notMem ho.2]
    simp))
  have hxS := disjoint_right.mp hrest hx'
  have hxH := in_old_support hx'
  rw [occupied_union,occupied_singleton,mem_union] at hxH
  rw [mem_insert,mem_insert,mem_singleton] at hx
  rcases hx.resolve_left (fun h => hxS (h.symm ▸ A.edge)) with rfl|rfl
  · exact hxH.elim (fun hj => disjoint_left.mp hfree hj ha)
      (fun hm => disjoint_left.mp (ho.feasible.disjoint_rest hi) (fixed_subset _ ha) hm)
  exact hxH.elim (fun hj => hro (support_subset_occupied hi ((mem_insert.mp (ht hj)).resolve_left hnr)))
    (fun hm => hro (in_old_support hm))


end
end Tuza.ColorPlan


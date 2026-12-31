import Tuza.PriorityJoin

/-! # Forcing a common target at a priority contact -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

theorem Opposed.at_book (A : C.Opposed d e) (hf : IsFeasible (triangles G) F)
    (hi : i ∈ books (F \ C.B)) (he : e ∈ support i) :
    d ∈ support i ∧ ∀ t ∈ i, d ∈ t ∨ e ∈ t := by
  obtain ⟨j,hj,hdj,hej,hall⟩ := A
  obtain rfl := hf.owner (mem_sdiff.mp (mem_filter.mp hi).1).1
    (mem_sdiff.mp (mem_filter.mp hj).1).1 he hej
  exact ⟨hdj,hall⟩

theorem Clashes.at_book (A : C.Clashes d e) (hf : IsFeasible (triangles G) F)
    (hi : i ∈ books (F \ C.B)) (he : e ∈ support i) : d ∈ support i := by
  obtain ⟨j,hj,hdj,hej⟩ := A.target
  obtain ⟨hi,hni⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  obtain rfl := zone_owner hf hi (mem_filter.mp hj).1 (zone_mem_of_support he) hej
  simpa [zone,hni] using hdj

theorem SideBase.member (A : C.SideBase S f e a d r) :
    {e,a,r} ∈ C.baseTriangles e := C.mem_baseTriangles.mpr ⟨A.triangle,_,_,_,A.call,A.red,rfl⟩

theorem SideBase.of_member (he : e ∈ S) (hne : e ≠ f) (hm : X ∈ C.baseTriangles e) :
    ∃ a d r, C.SideBase S f e a d r ∧ X = {e,a,r} := by
  obtain ⟨ht,a,d,r,hc,hr,rfl⟩ := C.mem_baseTriangles.mp hm
  exact ⟨_,_,_,⟨he,hne,ht,hc,hr⟩,rfl⟩

theorem SideBase.off_book (A : C.SideBase S f e a d r)
    (hf : IsFeasible (triangles G) F) (_hi : i ∈ books (F \ C.B))
    (hd : d ∈ support i) (hg : C.Calls b l) (hbg : a = b) : l ∈ support i := by
  subst b
  obtain ⟨j,hj,ha,hdj⟩ := A.call
  obtain ⟨p,hp,ha',hlp⟩ := hg
  have hjF := (mem_sdiff.mp (mem_filter.mp (C.ordinary hj)).1).1
  have hpF := (mem_sdiff.mp (mem_filter.mp (C.ordinary hp)).1).1
  obtain rfl := hf.owner hjF hpF (fixed_subset _ ha) (fixed_subset _ ha')
  rw [card_le_one.mp ((hf.valid _ hjF).closings_card (mem_filter.mp (C.ordinary hj)).2)
    _ hlp _ hdj]
  exact hd

theorem Giant.side_exists (A : C.Giant S f e m a r i) (hf : IsFeasible (triangles G) F) :
    ∃ k b d s, C.SideBase S f k b d s := by
  rcases A.added with ⟨_,b,d,s,hc,_,hr,ht⟩|⟨b,d,s,hc,_,hr,ht⟩
  · exact ⟨_,_,_,_,A.second,(A.distinct hf).1.symm,ht,hc,hr⟩
  · exact ⟨_,_,_,_,A.last,(A.distinct hf).2.1.symm,ht,hc,hr⟩

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h

theorem spokes (A : C.Giant S f e m a r i) (B : C.Giant T g k n b s j)
    (hrt : r ≠ t) (hst : s ≠ t) (hrs : r ≠ s) : i = j := by
  by_cases hh : a = b
  · exact h.feasible.owner (mem_sdiff.mp (mem_filter.mp A.book).1).1
      (mem_sdiff.mp (mem_filter.mp B.book).1).1 A.spoke (hh.symm ▸ B.spoke)
  have H := J.requests h (A.side h.feasible) (B.side h.feasible) B.outer hrt hst hrs hh
  have hp := H.spokes h A.ordinary B.ordinary
  exact h.feasible.owner (mem_sdiff.mp (mem_filter.mp A.book).1).1
    (mem_sdiff.mp (mem_filter.mp B.book).1).1 A.spoke (hp.at_book h.feasible B.book B.spoke).1

theorem base_against_spoke (A : C.SideBase S f e a d r) (B : C.Giant T g k n b s j)
    (hrt : r ≠ t) (hst : s ≠ t) (hrs : r ≠ s) :
    d = b ∨ C.Opposed d b := by
  have hab := ne_of_mem_of_not_mem A.call.base_core B.off
  have H := J.requests h A.contact (B.side h.feasible) B.outer hrt hst hrs hab
  exact or_iff_not_imp_left.mpr fun hne =>
    H.base_spoke h A.call B.ordinary (A.separate h J.left) hne

theorem base_target (A : C.SideBase S f e a d r) (B : C.Giant T g k n b s j)
    (hrt : r ≠ t) (hst : s ≠ t) (hrs : r ≠ s) : d ∈ support j := by
  rcases J.base_against_spoke h A B hrt hst hrs with he|ho
  · exact he.symm ▸ B.spoke
  · exact (ho.at_book h.feasible B.book B.spoke).1

theorem different_red (A : C.Giant S f e m a r i) (B : C.Giant T g k n b s j)
    (hrt : r ≠ t) (hst : s ≠ t) (hrs : r ≠ s) (U : C.SideBase S f p q d l) :
    l = t ∨ l = s := by
  by_contra! hh
  have hd := J.base_target h U B hh.1 hst hh.2
  rw [← J.spokes h A B hrt hst hrs] at hd
  exact A.target_ne h U.edge U.other U.call U.red U.triangle hd

end PriorityJoin
end Tuza.ColorPlan


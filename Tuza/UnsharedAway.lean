import Tuza.UnsharedLocal
import Tuza.DuoDraws

/-! # Opposing long demands that cannot occur away from the two short reds -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets


namespace PriorityJoin
variable (A : C.Giant S f g m a r i) (U : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (J : C.PriorityJoin S T f l k)

include h hi A J

theorem giant_no_Y (H : C.AtY T l) : False :=
  (H.restrictions h hi J.flip).2.1 (A.priority h.feasible)

include U ho

theorem giant_no_P (H : C.PriorityP T l) : False := by
  have hh := (J.flip.P_giant h hi A H).2 U
  obtain ⟨j,hj,hm⟩ := C.inBlock t hh
  exact ho (zone_sub_extended (mem_filter.mp (C.sub hj)).1
    (show t ∈ C.zone j from by rw [zone,ite_eq_left hj];exact hm))

theorem giant_no_L (H : C.PriorityL T l e s) : False := by
  have hh := (J.flip.L_giant h hi A H).2 U
  obtain ⟨j,hj,hm⟩ := C.inBlock t hh
  exact ho (zone_sub_extended (mem_filter.mp (C.sub hj)).1
    (show t ∈ C.zone j from by rw [zone,ite_eq_left hj];exact hm))

omit hi ho in
theorem giant_no_M (hr : k ≠ r) (ht : k ≠ t) (H : C.AtM T l) : False := by
  obtain ⟨e,n,b',s,B⟩ := H
  obtain ⟨j,hj,hb,hc⟩ := B.ordinary
  have Y : C.ShortSpoke T l e b' s j := ⟨B.lists.single,B.lists.long,B.lists.first,
    B.lists.ef,hj,hb,hc,B.short.outer,B.short.triangle,fun _ hB => B.lists.short_only h hB.any⟩
  have hw : C.PairedShortKeys T l s := by
    intro p hp hn
    rw [B.face h.feasible,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact B.lists.left
    · exact B.lists.right
    exact False.elim (hn rfl)
  exact J.no_paired h A hr.symm hw U ht.symm Y

omit ho in
theorem giant_no_BC (hr : k ≠ r) (ht : k ≠ t) (H : C.PriorityBC T l) : False := by
  obtain ⟨e,E⟩ := H.side
  have W := J.flip
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := W.shape h.feasible
  obtain ⟨_,_,_,_,_,hh,_⟩ := W.merged_mixed h hi E A hn hr.symm
  have hm : s(v,w) ∈ ({p,b,t} : Finset (Sym2 V)) := by
    rw [(hh _ U.edge U.other _ U.member).2,book_sides]
    simp [Sym2.eq_swap (a := v) (b := w)]
  rw [mem_insert,mem_insert,mem_singleton] at hm
  exact hm.elim (fun heq => J.outer (mem_union_left _ (IsFeasible.single_sub J.left
    (heq.symm ▸ U.edge)))) fun hh => hh.elim
      (fun heq => U.contact.avoid_outer J.outer heq.symm) ht

end PriorityJoin
end
end Tuza.ColorPlan

import Tuza.LinkedPriorities

/-! # An opposite giant must share the joining red (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h hinj in
theorem LinkedBase.giant (A : C.LinkedBase S f e a d p l r) (J : C.PriorityJoin S T f g t)
    (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r')
    (B : C.Giant T g k n b s j)
    {q' l' : Sym2 V} (Z : C.SideBase T g m q q' l') : s = t ∨ l' = t := by
  by_contra! hh
  have hrs : r ≠ s := by
    rintro rfl
    exact A.reject_hit h hinj J (B.side h.feasible) (.inl B.ordinary) U hr' hne
  have hd := J.base_target h A.side B (A.join_ne h J) hh.1 hrs
  have hle := (J.mixed_red h hinj B A.side A.outer (A.join_ne h J) hd Z).resolve_left hh.2
  subst l'
  obtain rfl := B.side_on Z hrs
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨c,hc,rfl,rfl,rfl,rfl,rfl⟩ := GuardLink.linked_align h J hn A Z.contact
  have hr't := U.inner_ne hn
  have hr's : r' = s := by
    by_contra hn'
    have hd' := J.base_target h U B hr't hh.1 hn'
    obtain ⟨hj,hcard⟩ := mem_filter.mp B.book
    exact (A.separate_targets h hinj U hr' hne J.left).2
      ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hcard⟩,zone_mem_of_support hd,zone_mem_of_support hd'⟩
  subst r'
  obtain ⟨α,β,z,he,ha,hs,_⟩ := named_contact U.triangle rfl
  have hz := U.common_tip h J.left J.right he ha hs
  obtain ⟨α',β',γ,hk,hb,hs',_⟩ := named_contact B.triangle rfl
  have hgeo : a' = s(x,z) ∧ b = s(y,z) ∧ s = s(u,z) := by
    subst a' b s
    clear * - he hk hn hz hs'
    simp only [List.mem_cons,List.not_mem_nil,List.nodup_cons,List.nodup_nil,Sym2.eq_iff] at *
    grind only
  rw [hgeo.1,hgeo.2.2] at U
  rw [hgeo.2.1,hgeo.2.2] at B
  exact J.mixed_book h B U A.side Z A.outer hd hn hz hc

end Tuza.ColorPlan

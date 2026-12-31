import Tuza.DuoCheapCostly

/-! # Two disjoint inputs at the opposing priority site -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


def DuoOpposed (C : ColorPlan G F) (S T : Edges V) : Prop :=
  ∃ e p r f k l, C.PriorityJoin S T e p r ∧ T ∈ C.scarceSites ∧
    f ∈ S ∧ f ≠ e ∧ C.ExteriorOption f k ∧ k ≠ r ∧ C.ExteriorOption e l ∧
    C.FanPriority T p

include h hi

theorem SideBase.different_apart (U : C.SideBase S p e a d r)
    (H : C.SideBase S p f b l s) (hs : {S} ∈ F) (hef : e ≠ f) : Apart d l := by
  obtain ⟨k,hk⟩ := C.tag_of_red U.red
  obtain ⟨m,hm⟩ := C.tag_of_red H.red
  by_cases hn : k = m
  case neg =>
    exact (C.two_base_contacts_apart h hi hs U.edge H.edge hef U.triangle H.triangle rfl rfl
      U.call H.call U.red H.red hk hm hn).1.ends
  subst m
  have hdl : d ≠ l := by
    rintro rfl
    obtain rfl := U.call.same_input H.call h.feasible hi
    exact hef (common_partner_unique h hs U.edge H.edge U.triangle H.triangle hk hm).1
  by_contra ha
  have hap := U.call.bases_apart H.call h.feasible hdl ha
  obtain ⟨x,hx,hxr⟩ := common_vertex_in_triangle U.triangle
    (by simp : a ∈ _) (by simp : r ∈ _)
  obtain ⟨y,hy,hys⟩ := common_vertex_in_triangle H.triangle
    (by simp : b ∈ _) (by simp : s ∈ _)
  have hxy : x ≠ y := fun he => hap x hx (he.symm ▸ hy)
  rcases hk with ⟨hk,rfl⟩|⟨i,hi',rfl,hR⟩
  · obtain rfl := C.exterior_tag hm hk
    exact ha (U.same_red_apart h hi H hs hef hk)
  have hS := BlockKit.tag_zone (i := (⟨i,hi'⟩ : C.B)) rfl hm
  have hR' : r ∈ C.zone i := by rw [zone,ite_eq_left hi']; exact hR
  obtain ⟨hiF,hc⟩ := mem_filter.mp (C.sub hi')
  have hh := (h.feasible.valid _ hiF).block_pair hc (C.closes _ hi').1
    (zone_on hR' hxr) (zone_on hS hys) hxy
  have had := (h.feasible.valid _ hiF).block_edge (C.closes _ hi').1 hh
  unfold Apart at ha
  push Not at ha
  obtain ⟨z,hz,hz'⟩ := ha
  have ho := U.call.link_occupied H.call h hdl hx hy hz hz' had
  exact C.tag_out h.feasible (.inr ⟨i,hi',rfl,hh⟩) ho

theorem DuoOpposed.witness (H : C.DuoOpposed S T) :
    ∃ p k b l s m b' l' s', p ∈ T ∧ C.NoBasicOff T p ∧
      C.SideBase T p k b l s ∧ C.SideBase T p m b' l' s' ∧ Apart l l' := by
  obtain ⟨e,p,r,_,_,_,J,hs,_,_,_,_,_,hp⟩ := H
  have hn := J.scarce_quiet h hs
  cases hp with
  | double hk hkp hh =>
    obtain ⟨x,y,hx,hy,hxy⟩ := hh
    obtain ⟨_,_,_,U,hu⟩ := hx.as_side hk hkp
    obtain ⟨_,_,_,B,hb⟩ := hy.as_side hk hkp
    exact ⟨_,_,_,_,_,_,_,_,_,J.second,hn,U,B,C.same_edge_inputs_of_tags h hi U.triangle B.triangle
      rfl rfl U.call B.call U.red B.red hu hb hxy⟩
  | both hk hm hkp hmp hkm hx hy =>
    obtain ⟨_,_,_,U,hu⟩ := hx.as_side hk hkp
    obtain ⟨_,_,_,B,hb⟩ := hy.as_side hm hmp
    exact ⟨_,_,_,_,_,_,_,_,_,J.second,hn,U,B,U.different_apart h hi B J.right hkm⟩
  | mixed _ hk _ hkp _ hb ho ht =>
    exact False.elim (hn _ hk hkp _ ⟨ho,_,hb.nonbase,ht⟩)

end
end Tuza.ColorPlan

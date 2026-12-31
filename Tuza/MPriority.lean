import Tuza.MGeometry

/-! # Priority restrictions opposite the long designation of M (§14)
The two exterior options of a B site must include the joining red.
No L, C, or paired-option priority site survives. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (B : C.MSpoke T g k m b s)
include J h B

theorem M_no_pair (X : C.NoBasicOff S f) (Y : C.NoBasicSpoke S)
    (A : C.SideBase S f e a d r) (A' : C.SideBase S f l a' d' r')
    (hr : r ≠ t) (hr' : r' ≠ t) (hd : Apart d d') : False := by
  have hh := J.requests h A.contact B.side B.short.outer hr (B.off_join h J)
    (A.avoid_red (J.M_red_far h B X A.edge)) (A.no_spoke B.ordinary)
  have hh' := J.requests h A'.contact B.side B.short.outer hr' (B.off_join h J)
    (A'.avoid_red (J.M_red_far h B X A'.edge)) (A'.no_spoke B.ordinary)
  have H := hh.base_spoke h A.call B.ordinary (A.separate h J.left) (J.M_input_ne h B A Y)
  have H' := hh'.base_spoke h A'.call B.ordinary (A'.separate h J.left) (J.M_input_ne h B A' Y)
  exact Clashes.meet h.feasible B.ordinary.off_ordinary_core (.inl H.flip) (.inl H'.flip) hd

include hinj

theorem M_no_P (A : C.PriorityP S f) : False := by
  have Y := NoBasicSpoke.of_partners h.feasible J.left A.empty
    (fun _ ht => A.single_partner h J.left J.first ht)
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨_,_,_,R⟩ := A.rows h.feasible J hn
  exact J.M_no_pair h B A.empty Y R.left R.right R.away R.away (R.inputs h.feasible hinj)

/-- This also covers two exterior options with an additional marked option. -/
theorem M_no_three (X : C.NoBasicOff S f) (he : e ∈ S) (hef : e ≠ f)
    (H : Three (C.BaseKey e)) : False := by
  have Y := NoBasicSpoke.of_partners h.feasible J.left X (fun T hT => by
    obtain ⟨ht,g,hg,t,hout,rfl⟩ := C.mem_basicTriangles.mp hT
    obtain ⟨k,l,_,hk,hl,_,hne,_⟩ := H
    obtain ⟨j,hj,hjn⟩ := (show Two (C.BaseKey e) from ⟨k,l,hk,hl,hne⟩).avoid t
    obtain ⟨P,hP,hp,hgP⟩ := C.base_loose_single h J.left he J.first hef hj hg
      (a := t) (.inl ⟨hout,rfl⟩) ht hjn.symm
    exact ⟨P,hP,hp,not_disjoint_iff.mpr ⟨_,by simp,hgP⟩⟩)
  have H' := J.fixed_room h B.side X B.short.outer (B.off_join h J) he hef
  obtain ⟨_,_,_,_,_,_,A,A',ha,ha',hd,_⟩ := H'.pair h hinj he hef H
  exact J.M_no_pair h B X Y A A' ha.join ha'.join hd

theorem M_no_L (A : C.PriorityL S f e r) : False :=
  J.M_no_three h hinj B A.empty A.side A.diff A.options

theorem M_shared (X : C.NoBasicOff S f) (he : e ∈ S) (hef : e ≠ f)
    (H : Two (C.ExteriorOption e)) :
    C.ExteriorOption e t ∧ (C.baseTriangles e).card = 2 := by
  obtain ⟨r,r',hr,hr',hne⟩ := H
  obtain ⟨a,d,A⟩ := hr.side he hef
  obtain ⟨a',d',A'⟩ := hr'.side he hef
  have hT : C.ExteriorOption e t := by
    by_contra hn
    exact J.two_exterior h hinj A A' B.side B.short.outer (.inl B.ordinary) (B.off_join h J)
      ⟨fun heq => hn (heq ▸ hr),A.avoid_red (J.M_red_far h B X he),A.no_spoke B.ordinary⟩
      ⟨fun heq => hn (heq ▸ hr'),A'.avoid_red (J.M_red_far h B X he),A'.no_spoke B.ordinary⟩
      hr.1 hr'.1 hne
  have hlo := (C.two_base_iff h J.left he).mp ⟨r,r',hr.2,hr'.2,hne⟩
  refine ⟨hT,le_antisymm ?_ hlo⟩
  by_contra! hh
  rw [← C.card_baseKeys h J.left he] at hh
  obtain ⟨p,q,a,hp,hq,ha,h₁,h₂,h₃⟩ := two_lt_card_iff.mp hh
  exact J.M_no_three h hinj B X he hef
    ⟨p,q,a,C.mem_baseKeys.mp hp,C.mem_baseKeys.mp hq,C.mem_baseKeys.mp ha,h₁,h₂,h₃⟩

end PriorityJoin

namespace AtM
variable (A : C.AtM T g) (J : C.PriorityJoin T S g f t)
include A J h

theorem no_Y (H : C.FacesY f) : False := by
  obtain ⟨_,_,_,_,B⟩ := A
  exact B.no_Y h J.flip H

include hinj

theorem guard : ¬ C.Dispensable S {g,f,t} := by
  obtain ⟨_,_,_,_,B⟩ := A
  exact B.guard h hinj J

theorem priority :
    ¬ C.PriorityP S f ∧ (∀ e r, ¬ C.PriorityL S f e r) ∧
    (C.PriorityBC S f → ∃ e ∈ S, e ≠ f ∧ C.ExteriorOption e t ∧
      (C.baseTriangles e).card = 2) := by
  obtain ⟨_,_,_,_,B⟩ := A
  refine ⟨J.flip.M_no_P h hinj B,fun _ _ => J.flip.M_no_L h hinj B,?_⟩
  intro X
  obtain ⟨e,he,hef,H⟩ := X.options
  exact ⟨e,he,hef,J.flip.M_shared h hinj B X.empty he hef H⟩

end AtM
end
end Tuza.ColorPlan

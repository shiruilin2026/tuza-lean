import Tuza.MultipleReserveMatched
import Tuza.DuoRoutedLaw

/-! # A shared long contact at a multiple-addition site is covered by a priority comparison -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T W R : Finset (Sym2 V)}
    {e f g k m n a b d l p q r s t r' a' d' b' l' s' : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
namespace PriorityJoin
variable (J : C.PriorityJoin S T e f r)
    (hk : k ∈ T) (hkf : k ≠ f) (hr : C.ExteriorOption k r)
    (ht : C.ExteriorOption k t) (hne : t ≠ r)

include J h hinj hk hkf hr ht hne

theorem reserve_no_P (H : C.PriorityP S e) : False := by
  obtain ⟨_,_,A⟩ := hr.side hk hkf
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨_,_,_,B⟩ := H.rows h.feasible J hn
  exact B.other_side h hinj ((A.reversed_join hn).1 ▸ ht) hne

theorem reserve_BC (hs : S ∈ C.scarceSites) (H : C.OptionSide S e g) :
    C.ExteriorOption g r ∧ (C.exteriorOptions g).card = 2 := by
  obtain ⟨_,_,A⟩ := hr.side hk hkf
  obtain ⟨_,_,U⟩ := ht.side hk hkf
  refine ⟨?_,?_⟩
  · obtain ⟨_,_,s,B,ho,hh⟩ := J.option_collision h hinj H U ht.1 hne
    obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
    have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
    have he : k ≠ s(u,y) := by
      rw [(A.reversed_join hn).1,ne_eq,Sym2.eq_iff]
      simp at hn
      grind only
    have hh' : t ≠ s(w,v) := by rw [Sym2.eq_swap]; exact hne
    have W := J.flip
    rw [Sym2.eq_swap (a := v) (b := w)] at W
    rcases hh with rfl|rfl|hh
    · exact B.exterior ho
    · obtain ⟨_,_,hh,_⟩ := GuardLink.reserve_red h W hn' hs U ht.1 hh' B
      exact False.elim (he hh)
    obtain ⟨_,_,heq,_⟩ := GuardLink.reserve_base h W hn' hs U ht.1 hh' (hh ▸ B)
    exact False.elim (he heq)
  rw [card_exteriorOptions J.left H.edge]
  exact H.card_two J.left (J.no_three_options h hinj H U ht.1 hne)

end PriorityJoin
end Tuza.ColorPlan

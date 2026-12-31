import Tuza.MultipleReserveCollision

/-! # A side base facing two unshared options lies on the common side -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T W R : Finset (Sym2 V)}
    {e f g k m n a b d l p q r s t r' a' d' b' l' s' : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup) (hs : tri u w y ∈ C.scarceSites)
    (A : C.SideBase (tri u v x) s(u,v) e a d r)
    (U : C.SideBase (tri u v x) s(u,v) e a' d' r')
    (B : C.SideBase (tri u w y) s(u,w) k b l s)
    (H : C.SideBase (tri u w y) s(u,w) m b' l' s')
    (hr : r ∉ extended G F) (hrt : r ≠ s(v,w)) (hst : s ≠ s(v,w))
    (hr' : r' ∉ extended G F) (hr't : r' ≠ s(v,w)) (hne : r ≠ r')
include h J hn hs A hr hrt

theorem reserve_red (B : C.SideBase (tri u w y) s(u,w) k b l r) :
    ∃ c, c ∉ [u,v,w,x,y] ∧ e = s(u,x) ∧ k = s(u,y) ∧ b = s(y,c) ∧
      a = s(x,c) ∧ r = s(u,c) := by
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  obtain ⟨c,hc,H⟩ := J'.mixed_align h hn' B A.contact
    ((J.scarce_quiet h hs).quiet h) hr (by rw [Sym2.eq_swap]; exact hrt)
  exact ⟨c, by simp at hc ⊢; grind only, H.2.1,H.1,H.2.2.2.1,H.2.2.1,H.2.2.2.2⟩

theorem reserve_base (B : C.SideBase (tri u w y) s(u,w) k a l s) :
    ∃ c, c ∉ [u,v,w,x,y] ∧ e = s(u,x) ∧ k = s(u,y) ∧ a = s(u,c) ∧
      r = s(x,c) ∧ s = s(y,c) := by
  obtain ⟨i,j,c,he,ha,hc,_⟩ := named_contact A.triangle rfl
  have ht := A.contact.outer_tip h J ((J.scarce_quiet h hs).quiet h) hr hrt hn he ha hc
  have h₁ := A.contact.side
  have h₂ := B.contact.side
  obtain ⟨p,q,z,hk,hb,hz,_⟩ := named_contact B.triangle rfl
  have h₃ := ha.symm.trans hb
  clear * - ht h₁ h₂ he ha hc hk hz h₃ hn
  subst e k a r s
  refine ⟨c,?_,?_⟩
  all_goals
    simp only [OffPriority,Sym2.eq_iff,List.mem_cons,List.not_mem_nil,List.nodup_cons,
      List.nodup_nil] at *
    grind (splits := 18) only

include hinj B U hr' hr't hne hst

theorem reserve_side : e = s(u,x) ∧ k = s(u,y) := by
  rcases J.reserve_collision h hinj A U B hr hrt hst hr' hr't hne with ((rfl|rfl)|(rfl|rfl))
  · obtain ⟨_,_,he,hk,_⟩ := J.reserve_red h hn hs A hr hrt B
    exact ⟨he,hk⟩
  · obtain ⟨_,_,he,hk,_⟩ := J.reserve_base h hn hs A hr hrt B
    exact ⟨he,hk⟩
  · obtain ⟨_,_,he,hk,_⟩ := J.reserve_red h hn hs U hr' hr't B
    exact ⟨he,hk⟩
  obtain ⟨_,_,he,hk,_⟩ := J.reserve_base h hn hs U hr' hr't B
  exact ⟨he,hk⟩

end GuardLink
end Tuza.ColorPlan

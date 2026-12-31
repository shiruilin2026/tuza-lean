import Tuza.OptionSides

/-! # Two endpoints with exterior options -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {a' b' d' l' r' s' : Sym2 V}
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
  (A : C.OptionSide (tri u v x) s(u,v) e) (B : C.OptionSide (tri u w y) s(u,w) k)
  (hn : [u,v,w,x,y].Nodup)

def LinkedTips (u x y : V) (a r b s : Sym2 V) : Prop :=
  ∃ z, (a = s(u,z) ∧ b = s(u,z) ∧ r = s(x,z) ∧ s = s(y,z)) ∨
    (r = s(u,z) ∧ s = s(u,z) ∧ a = s(x,z) ∧ b = s(y,z))

omit [DecidableEq V] [Fintype V] in
theorem LinkedTips.same (H : LinkedTips u x y a r b s) : a = b ∨ r = s := by
  rcases H with ⟨_,h|h⟩
  · exact .inl (h.1.trans h.2.1.symm)
  exact .inr (h.1.trans h.2.1.symm)

include J h A B hn in
theorem option_aligned (U : C.SideBase (tri u v x) s(u,v) e a d r)
    (W : C.SideBase (tri u w y) s(u,w) k b l s)
    (hr : r ∉ extended G F) (hs : s ∉ extended G F) (hrt : r ≠ s(v,w))
    (hst : s ≠ s(v,w)) (heq : r = s ∨ a = b) :
    e = s(u,x) ∧ k = s(u,y) ∧ LinkedTips u x y a r b s := by
  obtain ⟨i,j,z,rfl,rfl,rfl,_⟩ := named_contact U.triangle rfl
  obtain ⟨p,q,c,rfl,rfl,rfl,_⟩ := named_contact W.triangle rfl
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  have hz := U.contact.outer_tip h J (B.empty.quiet h) hr hrt hn rfl rfl rfl
  have hc := W.contact.outer_tip h J' (A.empty.quiet h) hs
    (by rw [Sym2.eq_swap (a := w) (b := v)]; exact hst) hn' rfl rfl rfl
  have hu := U.contact.side
  have hw := W.contact.side
  clear * - hz hc hu hw heq hn
  refine ⟨?_,?_,z,?_⟩
  all_goals
    simp only [OffPriority,Sym2.eq_iff,List.mem_cons,List.not_mem_nil,List.nodup_cons,
      List.nodup_nil] at *
    grind (splits := 20) only

include J h hinj A B hn in
theorem option_fork (W : C.SideBase (tri u w y) s(u,w) k b l s)
    (hs : s ∉ extended G F) (hst : s ≠ s(v,w)) :
    (e = s(v,x) ∧ C.ExteriorOption e s(v,w)) ∨
    (e = s(u,x) ∧ k = s(u,y) ∧ ∃ a d r, C.SideBase (tri u v x) s(u,v) e a d r ∧
      r ∉ extended G F ∧ LinkedTips u x y a r b s) := by
  obtain ⟨a,d,r,U,hr,hh⟩ := J.option_collision h hinj A W hs hst
  by_cases he : r = s(v,w)
  · subst r
    exact .inl ⟨(U.join_red hn).1,U.exterior hr⟩
  obtain ⟨h₁,h₂,h₃⟩ := option_aligned h J A B hn U W hr hs he hst (hh.resolve_left he)
  exact .inr ⟨h₁,h₂,a,d,r,U,hr,h₃⟩

include J h hinj A B hn in
theorem options_either :
    (e = s(v,x) ∧ k = s(w,y) ∧ C.ExteriorOption e s(v,w) ∧ C.ExteriorOption k s(v,w)) ∨
    (e = s(u,x) ∧ k = s(u,y)) := by
  obtain ⟨a,d,r,U,hr,hrt⟩ := A.away s(v,w)
  obtain ⟨b,l,s,W,hs,hst⟩ := B.away s(v,w)
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  rcases option_fork h hinj J A B hn W hs hst with ⟨he,he'⟩|⟨he,hk,_⟩
  · rcases option_fork h hinj J' B A hn' U hr
      (by rw [Sym2.eq_swap (a := w) (b := v)]; exact hrt) with ⟨hk,hk'⟩|⟨hk,he,_⟩
    · rw [Sym2.eq_swap (a := w) (b := v)] at hk'
      exact .inl ⟨he,hk,he',hk'⟩
    exact .inr ⟨he,hk⟩
  exact .inr ⟨he,hk⟩

end Tuza.ColorPlan


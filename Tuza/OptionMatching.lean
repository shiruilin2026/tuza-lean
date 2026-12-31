import Tuza.OptionCommon

/-! # The option pairs through the common endpoint form a matching -/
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
  (A : C.OptionSide (tri u v x) s(u,v) s(u,x)) (B : C.OptionSide (tri u w y) s(u,w) s(u,y))
  (hn : [u,v,w,x,y].Nodup)

include J h hinj A B hn in
theorem common_pair (U : C.SideBase (tri u v x) s(u,v) s(u,x) a d r)
    (hr : r ∉ extended G F) :
    ∃ z l, r = s(u,z) ∧ a = s(x,z) ∧
      C.SideBase (tri u w y) s(u,w) s(u,y) s(y,z) l r := by
  obtain ⟨b,l,s,W,hs,z,H⟩ := common_mate h hinj J A B hn U hr
  rcases H with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact (no_common_base h hinj J A B hn U W hr hs).elim
  exact ⟨z,l,rfl,rfl,W⟩

include J h hinj A B hn in
theorem same_options : ∀ r, C.ExteriorOption s(u,x) r ↔ C.ExteriorOption s(u,y) r := by
  intro r
  constructor
  · intro hr
    obtain ⟨_,_,U⟩ := hr.side A.edge A.other
    obtain ⟨_,_,_,_,W⟩ := common_pair h hinj J A B hn U hr.1
    exact W.exterior hr.1
  intro hr
  obtain ⟨_,_,W⟩ := hr.side B.edge B.other
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  obtain ⟨_,_,_,_,U⟩ := common_pair h hinj J' B A hn' W hr.1
  exact U.exterior hr.1

include J h hinj A B hn in
theorem cross_inputs (U : C.SideBase (tri u v x) s(u,v) s(u,x) a d r)
    (W : C.SideBase (tri u w y) s(u,w) s(u,y) b l s)
    (hr : r ∉ extended G F) (hs : s ∉ extended G F)
    (hne : r ≠ s) : C.Clashes d l := by
  have hne' : a ≠ b := by
    intro heq
    have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
    obtain ⟨_,_,H⟩ := option_aligned h J A B hn U W hr hs (U.inner_ne hn)
      (by rw [Sym2.eq_swap (a := v) (b := w)]; exact W.inner_ne hn') (.inr heq)
    rcases H with ⟨z,⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,_⟩⟩
    · exact no_common_base h hinj J A B hn U W hr hs
    · exact hne rfl
  exact (common_trade h hinj J hn U W hr hs hne hne').1

include J h hinj A B hn in
theorem option_matching {w' y' : V}
    (J' : C.PriorityJoin (tri u v x) (tri u w' y') s(u,v) s(u,w') s(v,w'))
    (B' : C.OptionSide (tri u w' y') s(u,w') s(u,y'))
    (hn' : [u,v,w',x,y'].Nodup) : y = y' ∧ w = w' := by
  obtain ⟨r,s,hr,hs,hne⟩ := A.two
  obtain ⟨_,_,U⟩ := hr.side A.edge A.other
  obtain ⟨_,_,V⟩ := hs.side A.edge A.other
  obtain ⟨z,l,hrz,_,W⟩ := common_pair h hinj J A B hn U hr.1
  obtain ⟨z',l',hrz',_,W'⟩ := common_pair h hinj J' A B' hn' U hr.1
  have he : z = z' := by
    have := hrz.symm.trans hrz'
    rw [Sym2.eq_iff] at this
    grind only
  subst z'
  have hc := cross_inputs h hinj J A B hn V W hs.1 hr.1 hne.symm
  have hc' := cross_inputs h hinj J' A B' hn' V W' hs.1 hr.1 hne.symm
  have heq := W.call.same_if_clash h hinj W'.call (C.calls_free h.feasible V.call)
    hc hc' (show z ∈ _ by simp) (by simp)
  have hy : y = y' := by rw [Sym2.eq_iff] at heq; grind only
  subst y'
  have heq := singleton_injective (h.feasible.owner J.right J'.right
    (show s(u,y) ∈ _ by simpa using B.edge) (by simpa using B'.edge))
  rw [tri_swap_last,tri_swap_last u w' y] at heq
  have ht := (h.feasible.valid _ J.right).subset (mem_singleton_self _)
  rw [tri_swap_last] at ht
  exact ⟨rfl,tri_tip_inj ht heq⟩

end Tuza.ColorPlan


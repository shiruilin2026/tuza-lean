import Tuza.Draft18Retain
import Tuza.LocalLong

/-! # The two actual conditional nominations at a shared-red third demand

The edge names in this file follow ThirdSpoke. The basic contact is
on vx with spoke vz, the third addition is on ux with base uz, and
the other addition has base p. Its two possible orientations lead to
different conditional tests.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {u v w x y z : V} {e f g p r t d l : Sym2 V}
    (h : IsOptimal (triangles G) F)

structure Nomination.Conditional18 (N : C.Nomination) (e p r g f : Sym2 V) : Prop where
  role : N.role = .both
  demand : N.demand = e
  base : N.base = p
  contact : N.contact = {e,p,r}
  required : ∀ b c, Simultaneous c e p → ¬ Simultaneous c g f → N.required b c

namespace ThirdSpoke
variable (H : C.ThirdSpoke u v x z d)
    (K : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ho : t ∉ extended G F)

def short18 (u v x z : V) (p : Sym2 V) :=
  shortSpoke s(v,x) s(v,z) s(u,x) s(u,z) p s(x,z)

def pre18 (C : ColorPlan G F) (u v x z : V) (p : Sym2 V) : C.MarkBuy :=
  fun _ _ c => short18 u v x z p c

include H
theorem sharedRow18 : ∃ N : C.Nomination,
    N.Conditional18 s(u,x) s(u,z) s(x,z) s(v,x) s(v,z) ∧
    ∀ X, N.local18 X := by
  refine ⟨Nomination.conditional H.third_probe true,⟨rfl,rfl,rfl,?_,?_⟩,
    fun _ => .inl H.no_third_reciprocal⟩
  · change tri u z x = _
    rw [book_sides,eq_swap (a := z) (b := x),insert_comm]
  intro b c ha hn
  refine ⟨ha,?_⟩
  change spin u v false c
  simp only [Simultaneous,Cut.same_mk] at ha hn
  unfold spin
  cases h₁ : c u <;> cases h₂ : c x <;> cases h₃ : c z <;> cases h₄ : c v <;>
    simp [h₁,h₂,h₃,h₄] at ha hn ⊢

include h K ho
theorem shortRow18 : ∃ N : C.Nomination,
    N.Conditional18 s(v,x) p t s(v,x) s(v,z) ∧
    ∀ X : C.MarkBuy, (∀ σ c, short18 u v x z p c ⊆ X true σ c) → N.local18 X := by
  obtain ⟨w,⟨rfl,rfl,P,hn⟩|⟨rfl,rfl,P⟩⟩ := H.short_probes h K ho
  · refine ⟨Nomination.conditional P true,⟨rfl,rfl,rfl,?_,?_⟩,fun _ _ => .inl hn⟩
    · change tri v w x = _
      rw [book_sides,eq_swap (a := w) (b := x),insert_comm]
    intro b c ha hh
    refine ⟨ha,?_⟩
    change spin v z true c
    simp [Simultaneous,ha.1] at hh
    simp [spin,hh]
  refine ⟨Nomination.conditional P true,⟨rfl,eq_swap,rfl,?_,?_⟩,?_⟩
  · change tri x w v = _
    rw [book_sides,eq_swap (a := w) (b := v),eq_swap (a := x) (b := v),insert_comm]
  · intro b c ha hh
    refine ⟨?_,?_⟩
    · change Simultaneous c s(x,v) s(x,w)
      rw [eq_swap (a := x) (b := v)]
      exact ha
    change spin x z false c
    simp only [Simultaneous,Cut.same_mk] at ha hh
    unfold spin
    cases h₁ : c v <;> cases h₂ : c x <;> cases h₃ : c z <;>
      simp [h₁,h₂,h₃] at ha hh ⊢
  intro X hx
  refine .inr (.inr ⟨u,⟨d,l,H,K⟩,?_⟩)
  intro σ c
  change shortSpoke s(x,v) s(z,v) s(u,x) s(u,z) s(x,w) s(x,z) c ⊆ _
  rw [eq_swap (a := x) (b := v),eq_swap (a := z) (b := v)]
  exact hx σ c

end ThirdSpoke
end
end Tuza.ColorPlan

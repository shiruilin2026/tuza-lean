import Tuza.Joint18Payment

/-! # A paired D′ request with an absent or marked opposite addition (§19) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
open JointBill
variable (A : C.TicketSheet J) (U : A.Reserve) {j : J} (h : IsOptimal (triangles G) F)
    (R : C.RequestPair r u w v z) (H : (A.row j).PairedAt r u w v)
include h R

/-- Neither end has a ticket on a released base. A marked addition, if any,
is a separate purchase on tails. -/
theorem outside_payment :
    ∃ Y : C.JointBill, Y.terms = 1 ∧ Y.price = 29 ∧
      ∀ b σ c, joint r u w c → ¬Disjoint (tri r u w) (Y.edges b σ c) := by
  have he := (joint_reads r u w).mono (by decide : 3 ≤ 21)
  let Y := event C (fun _ => joint r u w) s(r,u) he
  refine ⟨Y,rfl,?_,fun b σ c hh => not_disjoint_iff.mpr ⟨s(r,u),by simp [tri],
      event_has C (fun _ => joint r u w) _ he σ (b := b) (c := c) hh⟩⟩
  rw [show Y.price = _ from always_price (C := C) _ s(r,u) he,R.collective_price h]
  norm_num

include H

/-- Only the first end has a ticket. The absent or marked end supplies
14.5 external units, independently of which rule the base selected. -/
theorem one_payment :
    ∃ Y : C.JointBill, Y.terms = 1 ∧ Y.price ≤ A.requestRate h.feasible U j + 29/2 ∧
      (∀ b σ c, joint r u w c → ¬Disjoint (tri r u w) (Y.edges b σ c)) ∧
      ∀ b σ c, A.protectedUse h.feasible U j b c (Y.edges b σ c) := by
  by_cases hj : A.alone h.feasible U j
  case neg =>
    obtain ⟨Y,ht,hp,hq⟩ := outside_payment h R
    refine ⟨Y,ht,?_,hq,fun b σ c => A.collective_base h.feasible U H.prime hj _⟩
    rw [hp,A.collective_charge h.feasible U _ H.paired H.prime hj]
    norm_num
  obtain ⟨e,he,hf⟩ := H.common
  let E := fun b c => A.retainedUse h.feasible U j b c ∨ joint r u w c
  have hr : Cut.Reads 21 (E true) :=
    (A.retained_reads h.feasible U j hj).pair (joint_reads r u w) Or
  let Y := event C E e hr
  refine ⟨Y,rfl,?_,?_,?_⟩
  · obtain ⟨y,t,hy⟩ := H.side
    have hp : 116 * mass (fun c => (A.row j).active c ∨ joint r u w c) - 29/2 = 29 :=
      R.mixed_price h hy
    have hx (b) : mass (E b) + mass (A.waive h.feasible U j b) =
        mass (fun c => (A.row j).active c ∨ joint r u w c) := A.mixed_mass h.feasible U H hj b
    rw [A.individual_charge h.feasible U _ hj]
    change 72 * mass (E true) + 44 * mass (E false) ≤ _
    unfold rebate
    linarith only [hx true,hx false,hp]
  · exact fun b σ c hh => not_disjoint_iff.mpr ⟨e,he,
      event_has C E e hr σ (b := b) (c := c) (.inr hh)⟩
  exact fun b σ c => A.individual_base h.feasible U hj hf (fun hh =>
      event_has C E e hr σ (b := b) (c := c) (.inl hh))

end TicketSheet

end
end Tuza.ColorPlan


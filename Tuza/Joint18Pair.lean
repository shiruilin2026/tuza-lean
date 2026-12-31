import Tuza.Joint18Bill

/-! # Collective and mixed pairs of D′ users, including the actual cancellation -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
open JointBill
variable (A : C.TicketSheet J) (hv : IsFeasible (triangles G) F) (U : A.Reserve)
    {j k : J} (h : IsOptimal (triangles G) F)

def protectedUse (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) (b : Bool)
    (c : V → Bool) (E : Finset (Sym2 V)) : Prop :=
  (A.row j).active c → ¬Disjoint (A.row j).contact ((A.register hv U).edges b c ∪ E)

structure PairPaid (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j k : J)
    (r u w : V) (Y : C.JointBill) : Prop where
  terms : Y.terms ≤ 3
  price : Y.price ≤ A.requestRate hv U j + A.requestRate hv U k
  request : ∀ b σ c, joint r u w c → ¬Disjoint (tri r u w) (Y.edges b σ c)
  first : ∀ b σ c, A.protectedUse hv U j b c (Y.edges b σ c)
  second : ∀ b σ c, A.protectedUse hv U k b c (Y.edges b σ c)

variable (R : C.RequestPair r u w v z)
  (H : (A.row j).PairedAt r u w v) (K : (A.row k).PairedAt r w u z)

theorem PairPaid.swap {A : C.TicketSheet J} {hv : IsFeasible (triangles G) F} {U : A.Reserve}
    {Y : C.JointBill} (H : A.PairPaid hv U j k r u w Y) : A.PairPaid hv U k j r w u Y := by
  refine ⟨H.terms,by rw [add_comm]; exact H.price,?_,H.second,H.first⟩
  rw [tri_swap_last,joint_swap]
  exact H.request

include hv

theorem collective_base (hp : (A.row j).role = .prime) (hn : ¬ A.alone hv U j)
    (E : Finset (Sym2 V)) : A.protectedUse hv U j b c E := by
  intro hc hd
  exact A.hits j hv U ⟨hc,by simp [hp]⟩ hn (hd.mono_right subset_union_left)

theorem individual_base (ha : A.alone hv U j)
    {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ (A.row j).contact)
    (hp : A.retainedUse hv U j b c → e ∈ E) : A.protectedUse hv U j b c E := by
  intro hc
  by_cases hw : A.waive hv U j b c
  · exact not_disjoint_iff.mpr ⟨_,(A.row j).mem_base,
      mem_union_left _ (A.waived hv U j ha hw).2.2⟩
  exact not_disjoint_iff.mpr ⟨e,he,mem_union_right _ (hp ⟨hc,hw⟩)⟩

include H

theorem mixed_mass (ha : A.alone hv U j) (b : Bool) :
    mass (fun c => A.retainedUse hv U j b c ∨ joint r u w c) + mass (A.waive hv U j b) =
      mass (fun c => (A.row j).active c ∨ joint r u w c) := by
  have ht := partition (fun c => (A.row j).active c ∨ joint r u w c) (A.waive hv U j b)
  have he : (fun c => ((A.row j).active c ∨ joint r u w c) ∧ A.waive hv U j b c) =
      A.waive hv U j b := by
    ext c
    exact ⟨And.right,fun hc => ⟨.inl (A.waived hv U j ha hc).1,hc⟩⟩
  have he' : (fun c => ((A.row j).active c ∨ joint r u w c) ∧ ¬A.waive hv U j b c) =
      fun c => A.retainedUse hv U j b c ∨ joint r u w c := by
    ext c
    have hu := fun hc => (A.waive_pair hv U j H ha (b := b) (c := c) hc).2.1
    unfold retainedUse
    tauto
  rw [he,he',add_comm] at ht
  exact ht

omit hv
include R K h

theorem both_collective (hj : ¬A.alone h.feasible U j) (hk : ¬A.alone h.feasible U k) :
    ∃ Y, A.PairPaid h.feasible U j k r u w Y := by
  have he := (joint_reads r u w).mono (by decide : 3 ≤ 21)
  let Y := event C (fun _ => joint r u w) s(r,u) he
  refine ⟨Y,⟨(by change 1 ≤ 3; decide),?_,?_,?_,?_⟩⟩
  · rw [A.collective_charge h.feasible U _ H.paired H.prime hj,
      A.collective_charge h.feasible U _ K.paired K.prime hk]
    exact le_of_eq ((always_price (C := C) _ s(r,u) he).trans (R.collective_price h))
  · exact fun b σ c hh => not_disjoint_iff.mpr ⟨s(r,u),by simp [tri],
      event_has C (fun _ => joint r u w) _ he σ (b := b) (c := c) hh⟩
  · exact fun b σ c => A.collective_base h.feasible U H.prime hj _
  exact fun b σ c => A.collective_base h.feasible U K.prime hk _

theorem mixed_payment (hj : A.alone h.feasible U j) (hk : ¬A.alone h.feasible U k) :
    ∃ Y, A.PairPaid h.feasible U j k r u w Y := by
  obtain ⟨e,he,hf⟩ := H.common
  let E := fun b c => A.retainedUse h.feasible U j b c ∨ joint r u w c
  have hr : Cut.Reads 21 (E true) :=
    (A.retained_reads h.feasible U j hj).pair (joint_reads r u w) Or
  let Y := event C E e hr
  refine ⟨Y,⟨(by change 1 ≤ 3; decide),?_,?_,?_,?_⟩⟩
  · obtain ⟨y,t,hy⟩ := H.side
    have hp : 116 * mass (fun c => (A.row j).active c ∨ joint r u w c) - 29/2 = 29 :=
      R.mixed_price h hy
    have hx (b) : mass (E b) + mass (A.waive h.feasible U j b) =
        mass (fun c => (A.row j).active c ∨ joint r u w c) := A.mixed_mass h.feasible U H hj b
    rw [A.individual_charge h.feasible U _ hj,A.collective_charge h.feasible U _ K.paired K.prime hk]
    change 72 * mass (E true) + 44 * mass (E false) ≤ _
    unfold rebate
    linarith only [hx true,hx false,hp]
  · exact fun b σ c hh => not_disjoint_iff.mpr ⟨e,he,
      event_has C E e hr σ (b := b) (c := c) (.inr hh)⟩
  · exact fun b σ c => A.individual_base h.feasible U hj hf (fun hh =>
      event_has C E e hr σ (b := b) (c := c) (.inl hh))
  exact fun b σ c => A.collective_base h.feasible U K.prime hk _

end TicketSheet

end
end Tuza.ColorPlan


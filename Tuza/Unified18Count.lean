import Tuza.SharedTicketsDeploy
import Tuza.LocalMarkCount

/-! # Local heads counts with a genuinely paired sheet and the §20 batch -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace TicketSheet
variable (A : C.TicketSheet J)

/-- This condition is vacuous on D′ nominations. It excludes conditional
switches paid from outside the sheet, not paired arms at a released base. -/
def NoBoth := ∀ j, (A.row j).role ≠ .both

omit [Fintype J] in
theorem NoBoth.separate {A : C.TicketSheet J} (H : A.NoBoth) : A.Separate :=
  fun j _ h _ _ => False.elim (H j h)

theorem NoBoth.ready {A : C.TicketSheet J} (H : A.NoBoth) (Y : C.MarkBuy) :
    A.ready A.plain Y := fun _ _ j ht => (H j ht.1).elim

theorem NoBoth.no_switch {A : C.TicketSheet J} (H : A.NoBoth)
    (h : IsOptimal (triangles G) F) (c : V → Bool) :
    (A.register h.feasible A.plain).insertSpokes c = ∅ := by
  let R := A.register h.feasible A.plain
  have hs : R.remove c ⊆ ∅ :=
    A.removable h A.plain (H.ready (fun _ _ _ => ∅) (fun _ => 0) c)
  have hz := R.remove_card h (A.unique h.feasible A.plain H.separate) c
  rw [subset_empty.mp hs,card_empty,Nat.cast_zero] at hz
  apply card_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (by
    apply (Nat.cast_le (α := ℚ)).mp
    rw [Nat.cast_zero]
    linarith only [hz,R.insert_card h c])

end TicketSheet

namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (h : IsOptimal (triangles G) F)
    (A : C.TicketSheet (J ⊕ B.lights))

def blank (C : ColorPlan G F) : Order V → C.MarkBuy := fun _ _ _ _ => ∅

theorem blank_bound (H : A.NoBoth) (π : Order V) :
    C.MarkBound (B.shared h A A.plain (blank C) π)
      (fun b σ c => (B.shared h A A.plain (blank C) π b σ c).card)
      19 (packingNumber G) := by
  refine ⟨fun _ _ _ => le_rfl,fun σ => ?_⟩
  let R := A.register h.feasible A.plain
  have hlc := B.heads_with_register h R π
  have empty (c : V → Bool) : R.insertSpokes c = ∅ := H.no_switch h c
  change Cut.IntegerBill _ _ (fun x => ((R.substitute ∅ (Cut.color x) ∪
    B.heads π (Cut.color x)).card : ℝ))
  change Cut.IntegerBill _ _ (fun x => ((B.heads π (Cut.color x) ∪
    R.edges true (Cut.color x)).card : ℝ)) at hlc
  simpa only [empty,Register.substitute,empty_sdiff,empty_union,union_comm] using hlc

end WeakBatch

end
end Tuza.ColorPlan


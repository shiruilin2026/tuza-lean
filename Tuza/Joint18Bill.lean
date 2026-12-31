import Tuza.Joint18Side
import Tuza.LocalMarkCount

/-! # Summing localized purchases with their branch-weighted prices -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

/-- Purchases at a request are counted separately even if another request
buys the same edge. The price is for the upper count itself. -/
structure JointBill (C : ColorPlan G F) where
  edges : C.MarkBuy
  amount : C.MarkTally
  terms : ℕ
  price : ℚ
  bound : C.MarkBound edges amount 21 terms
  paid : C.tallyWeight amount ≤ (price : ℝ)

namespace JointBill
variable (C)

def on (E : Bool → Event V) (e : Sym2 V) : C.MarkBuy :=
  fun b _ c => if E b c then {e} else ∅

def event (E : Bool → Event V) (e : Sym2 V) (he : Cut.Reads 21 (E true)) :
    C.JointBill where
  edges := on C E e
  amount := fun b σ c => (on C E e b σ c).card
  terms := 1
  price := 72 * mass (E true) + 44 * mass (E false)
  bound := by
    rw [Nat.cast_one]
    exact MarkBound.exact_size (fun σ =>
      he.map (fun p : Prop => ((if p then {e} else ∅) : Finset (Sym2 V)).card))
  paid := by
    rw [C.tally_exact]
    have h (b : Bool) (c : V → Bool) :
        (𝔼 σ, ((on C E e b σ c).card : ℚ)) = Credits.bit (E b c) := by
      by_cases hx : E b c <;> simp [on,hx,Credits.bit]
    simp only [markBill,h,mass,le_refl]

theorem event_has (E : Bool → Event V) (e : Sym2 V) (he : Cut.Reads 21 (E true))
    (σ : C.B → Fin 3) (h : E b c) : e ∈ (event C E e he).edges b σ c := by
  change e ∈ on C E e b σ c
  simp [on,h]

variable {C}

def plus (P Q : C.JointBill) : C.JointBill where
  edges := fun b σ c => P.edges b σ c ∪ Q.edges b σ c
  amount := fun b σ c => P.amount b σ c + Q.amount b σ c
  terms := P.terms + Q.terms
  price := P.price + Q.price
  bound := by rw [Nat.cast_add]; exact P.bound.union Q.bound
  paid := by rw [C.tally_add,Rat.cast_add]; exact add_le_add P.paid Q.paid

def pool (P : J → C.JointBill) : C.JointBill where
  edges := MarkBuy.pack (fun i => (P i).edges)
  amount := fun b σ c => ∑ i, (P i).amount b σ c
  terms := ∑ i, (P i).terms
  price := ∑ i, (P i).price
  bound := by rw [Nat.cast_sum]; exact MarkBound.pack (fun i => (P i).bound)
  paid := by rw [C.tally_sum (fun i => (P i).amount),Rat.cast_sum]
             exact sum_le_sum (fun i _ => (P i).paid)

theorem includes (P : J → C.JointBill) (i : J) (σ : C.B → Fin 3) :
    (P i).edges b σ c ⊆ (pool P).edges b σ c :=
  fun _ h => mem_biUnion.mpr ⟨_,mem_univ i,h⟩

theorem always_price (E : Event V) (e : Sym2 V) (he : Cut.Reads 21 E) :
    (event C (fun _ => E) e he).price = 116 * mass E := by
  change 72 * mass E + 44 * mass E = _
  ring

omit [Fintype V] in
theorem joint_reads (r u w : V) : Cut.Reads 3 (joint r u w) := by
  refine ⟨{r,u,w},(card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _),?_⟩
  intro c d he
  simp [joint,Simultaneous,he r (by simp),he u (by simp),he w (by simp)]

theorem use_reads (N : C.Nomination) : Cut.Reads 3 N.active :=
  joint_reads N.b N.a N.x

end JointBill

end
end Tuza.ColorPlan


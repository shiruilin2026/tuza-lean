import Tuza.TicketActivation

/-! # Graph ticket purchases and scaled prices (§18)

L and M are conditional uses on both branches and heads only.
B denotes light uses, and A the additional collective uses.
-/
namespace Tuza
open Finset Sym2 Tickets
open Credits (bit halfPow N U collective PricedBase)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {D : Tickets.Tests V} {S L M B A : Finset V}

namespace Tickets.Tests
variable (D)

def buy (S A : Finset V) (c : V → Bool) : Finset (Sym2 V) :=
  if D.pay S A c then {s(D.b,D.x)} else ∅

omit [DecidableEq V] [Fintype V] in
theorem buy_iff (c : V → Bool) : s(D.b,D.x) ∈ D.buy S A c ↔ D.pay S A c := by
  unfold buy
  split <;> simp_all

theorem buy_mass (S A : Finset V) :
    (𝔼 c, ((D.buy S A c).card : ℚ)) = mass (D.pay S A) := by
  refine expect_congr rfl fun c _ => ?_
  by_cases h : D.pay S A c <;> simp [buy,h]

def weight (L M B A : Finset V) : ℚ :=
  72 * mass (D.pay (L ∪ M) (A ∪ B)) + 44 * mass (D.pay L A)

theorem cost (L M B A : Finset V) :
    72 * (𝔼 c, ((D.buy (L ∪ M) (A ∪ B) c).card : ℚ)) +
      44 * (𝔼 c, ((D.buy L A c).card : ℚ)) = D.weight L M B A := by
  rw [D.buy_mass,D.buy_mass,weight]

omit [DecidableEq V] [Fintype V] in
theorem purchase {a : V} (c : V → Bool) (h : D.cross c)
    (hu : (a ∈ S ∧ D.need a c) ∨ (a ∈ A ∧ D.active a c)) : s(D.b,D.x) ∈ D.buy S A c :=
  (D.buy_iff c).mpr ⟨h,hu.imp (fun hh => ⟨_,hh⟩) (fun hh => ⟨_,hh⟩)⟩

theorem bound (H : D.Valid (L ∪ M)) (J : D.Fresh (L ∪ M) (A ∪ B))
    (hd : Disjoint L M) (he : Disjoint A B) :
    D.weight L M B A ≤ collective A.card L.card M.card B.card := by
  have hh := D.payment_bound H J
  have ht := D.payment_bound (H.mono (show L ⊆ L ∪ M from subset_union_left))
    (J.mono subset_union_left (show A ⊆ A ∪ B from subset_union_left))
  rw [card_union_of_disjoint hd,card_union_of_disjoint he] at hh
  have hu := Credits.collective_expansion A.card 0 L.card M.card B.card
  rw [Nat.add_zero] at hu
  rw [weight,hu]
  linarith only [hh,ht]

end Tickets.Tests

namespace ColorPlan

structure TicketGroup (C : ColorPlan G F) (D : Tickets.Tests V) (L M B : Finset V) : Prop where
  probe : ∀ a ∈ L ∪ M, C.ProbeOn D a
  light : ∀ a ∈ B, C.FreeUse D a
  split : Disjoint L M
  separate : Disjoint (L ∪ M) B

namespace TicketGroup
variable (J : C.TicketGroup D L M B) (h : IsOptimal (triangles G) F)
include J h

theorem valid : D.Valid (L ∪ M) := probes_valid h J.probe

theorem fresh : D.Fresh (L ∪ M) B := free_fresh h J.probe J.light J.separate

theorem with_collective (H : ∀ a ∈ A, C.FreeUse D a) (hn : Disjoint (L ∪ M ∪ B) A) :
    D.weight L M B A ≤ collective A.card L.card M.card B.card := by
  obtain ⟨ha,hb⟩ := disjoint_union_left.mp hn
  exact D.bound (J.valid h) ((free_fresh h J.probe H ha).union (J.fresh h)) J.split hb.symm

theorem basic : D.weight L M B ∅ ≤ U L.card M.card B.card := by
  simpa [collective,halfPow] using J.with_collective h (A := ∅) (by simp) (by simp)

theorem normal_quote (hn : L.card ≠ 2 ∨ M.card ≠ 0 ∨ B.card ≠ 1) :
    PricedBase (D.weight L M B ∅) (Credits.C L.card M.card B.card) :=
  ⟨_,_,.basic _ _ _ hn,Rat.cast_le.mpr (J.basic h),le_rfl⟩

theorem independent (hl : L.card = 2) (hm : M.card = 0) (hb : B.card = 1)
    (hn : ∀ a ∈ L, D.tip a ∉ L) :
    PricedBase (D.weight L M B ∅) (Credits.C L.card M.card B.card) := by
  obtain rfl := card_eq_zero.mp hm
  have hv := J.valid h
  have hf := J.fresh h
  rw [union_empty] at hv hf
  have hh := D.unpaired_bound hv hf hn
  have ht := D.unpaired_bound hv (Tickets.Tests.Fresh.empty D L) hn
  rw [hl,hb] at hh
  rw [hl,card_empty,show halfPow 0 = 1 by simp [halfPow],one_mul] at ht
  rw [hl,card_empty,hb]
  refine ⟨_,_,.independent,Rat.cast_le.mpr ?_,le_rfl⟩
  rw [Tickets.Tests.weight,empty_union,union_empty]
  linarith only [hh,ht]

theorem collective_quote (H : ∀ a ∈ A, C.FreeUse D a) (hn : Disjoint (L ∪ M ∪ B) A)
    (ha : 0 < A.card) :
    let c := if A.card = 1 then 28 - Credits.singleAllowance L.card M.card B.card
      else if A.card = 2 then (27/2 : ℚ) + 16 else (27/2 : ℚ) * A.card
    PricedBase (D.weight L M B A) ((Credits.C L.card M.card B.card + c : ℚ) : ℝ) := by
  intro c
  have hh := J.with_collective h H hn
  unfold c
  split
  · rename_i he
    rw [he] at hh
    rw [← add_sub_assoc]
    exact ⟨_,_,.one _ _ _,Rat.cast_le.mpr hh,le_rfl⟩
  split
  · rename_i he
    rw [he] at hh
    rw [← add_assoc]
    exact ⟨_,_,.two _ _ _,Rat.cast_le.mpr hh,le_rfl⟩
  exact ⟨_,_,.many _ _ _ _ (by omega),Rat.cast_le.mpr hh,le_rfl⟩

end TicketGroup
end ColorPlan
end
end Tuza

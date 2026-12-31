import Tuza.SharedQuote

/-! # Three groups using a common pool of K recipients -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V]
open MixedReceipts


def quoteG : ℝ := 9/2 * X.soloGroup21.card + 3 * (fans X.requests21).card
def quoteZ : ℝ := 4 * X.fanGroup21.card + 3 * (fans X.fanRequests21).card
def quoteD : ℝ := 5 * (X.freshD19 X.fullMixed21).card +
  3 * (fans (X.freshOrder19 X.fullMixed21)).card

include h hi in
theorem quote_g : X.Quote X.mixedGroup21 X.quoteG (fans X.requests21) (book X.requests21) := by
  obtain ⟨U,hA,hr⟩ := X.mixed_account21 h hi
  refine ⟨_,_,_,_,fan_target X.requests21,hA,hr,X.mixed_terms21,?_⟩
  have H := X.mixed_rate21
  unfold mixedCredit21 at H
  unfold quoteG
  linarith only [H]

omit [Nonempty V] in
include h in
theorem quote_z : X.Quote X.fanGroup21 X.quoteZ (fans X.fanRequests21) (book X.fanRequests21) := by
  obtain ⟨U,hA,hr⟩ := X.fan_account21 h
  refine ⟨_,_,_,_,fan_target X.fanRequests21,hA,hr,
    by linarith only [Nat.cast_nonneg (α := ℝ) X.fanGroup21.card],?_⟩
  have hc := congrArg (Nat.cast : ℕ → ℝ) (count X.fanRequests21)
  simp only [Nat.cast_add,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_ofNat] at hc
  rw [quoteZ,Fintype.card_coe,Fintype.card_coe]
  linarith only [hc]

include h in
theorem quote_d : X.Quote (X.freshGroup19 X.fullMixed21) X.quoteD
    (fans (X.freshOrder19 X.fullMixed21)) (book (X.freshOrder19 X.fullMixed21)) := by
  let A := X.freshOrder19 X.fullMixed21
  let Z (S : Edges V) := if hs : S ∈ X.freshGroup19 X.fullMixed21 then
    ({(A ⟨S,hs⟩).contact} : Finset (Edges V)) else ∅
  have hp := LatePair.Solo.pool (C := C) (E := X.freshGroup19 X.fullMixed21) Z (fun _ => 69) (fun _ => 1)
    (fun S hs => by rw [show Z S = _ from dite_eq_left hs]; exact (X.freshLabel19 X.fullMixed21 ⟨S,hs⟩).solo h)
  refine ⟨y A,_,_,_,fan_target A,hp,?_,?_,?_⟩
  · intro T ht
    obtain ⟨S,hs,ht⟩ := mem_biUnion.mp ht
    rw [show Z S = _ from dite_eq_left hs,mem_singleton] at ht
    rw [ht]
    exact MixedReceipts.routed A ⟨S,hs⟩
  · simp only [sum_const,nsmul_eq_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) (X.freshGroup19 X.fullMixed21).card]
  have hc := congrArg (Nat.cast : ℕ → ℝ) (MixedReceipts.count A)
  rw [Nat.cast_add,Fintype.card_coe,X.fresh_card19] at hc
  rw [quoteD,Fintype.card_coe,Fintype.card_coe,sum_const,nsmul_eq_mul,X.fresh_card19]
  dsimp only [A] at hc ⊢
  linarith only [hc]

def jointOrders := Sum.elim (Sum.elim (book X.requests21) (book X.fanRequests21))
  (book (X.freshOrder19 X.fullMixed21))
def sharedCredit : ℝ := X.quoteG + X.quoteZ + X.quoteD + KRequest19.refund X.jointOrders

include h hi in
theorem share_registered : X.Registered21 X.paidGZD19 X.sharedCredit
    (X.MainY21 ⊕ ↥(fans (X.freshOrder19 X.fullMixed21)))
    (X.MainBook21 ⊕ ↥(rest (X.freshOrder19 X.fullMixed21))) :=
  (((X.quote_g h hi).combine (X.quote_z h) (X.fan_disjoint21 h hi)).combine
    (X.quote_d h) (X.fresh_disjoint19 X.fullMixed21)).register

end
end Tuza.ColorPlan.RegularIndex


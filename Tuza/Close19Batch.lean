import Tuza.Close19Local

/-! # Exterior requests using both the §18 allowance and §20 rebates -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open MixedReceipts
variable (X : C.RegularIndex) (E : Finset (Edges V)) (all : Bool) (Y : C.ScarceTable)

def extBonus19 : ℝ := (X.extSites19 E all).card/2 +
  KRequest19.rebate Y (book (X.extOrder19 E all))

theorem extBonus19_nonneg : 0 ≤ X.extBonus19 E all Y :=
  add_nonneg (by positivity) (KRequest19.rebate_nonneg _ _)

include h in
theorem ext_priced19 :
    X.Priced19 Y (X.extGroup19 E all) (X.extCredit19 E all + X.extBonus19 E all Y)
      (fans (X.extOrder19 E all)) (rest (X.extOrder19 E all)) := by
  let A := X.extOrder19 E all
  let Z (S : Edges V) := if hs : S ∈ X.extGroup19 E all then
    ({(A ⟨S,hs⟩).contact} : Finset (Edges V)) else ∅
  let q (S : Edges V) := if hs : S ∈ X.extGroup19 E all then
    C.exteriorPrice19 (X.extLabel19 E all ⟨S,hs⟩).e - 1/2 else 0
  have hp := LatePair.BilledSolo19.pool (C := C) (E := X.extGroup19 E all) Z q (fun _ => 1)
    (fun S hs => by
      rw [show Z S = _ from dite_eq_left hs,show q S = _ from dite_eq_left hs]
      exact (X.extLabel19 E all ⟨S,hs⟩).prime.billed19 h)
  refine ⟨y A,book A,_,_,_,fan_target A,hp,?_,?_,?_⟩
  · intro T ht
    obtain ⟨S,hs,ht⟩ := mem_biUnion.mp ht
    rw [show Z S = _ from dite_eq_left hs,mem_singleton] at ht
    rw [ht]
    exact MixedReceipts.routed A ⟨S,hs⟩
  · simp only [sum_const,nsmul_eq_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) (X.extGroup19 E all).card]
  have hc := congrArg (Nat.cast : ℕ → ℝ) (MixedReceipts.count A)
  rw [Nat.cast_add,Fintype.card_coe] at hc
  have hq : (∑ S ∈ X.extGroup19 E all, q S) =
      ∑ i, (C.exteriorPrice19 (X.extLabel19 E all i).e - 1/2) := by
    rw [← sum_coe_sort _ q]
    exact sum_congr rfl fun i _ => by simp [q,i.property]
  rw [extCredit19,extBonus19,Fintype.card_coe,Fintype.card_coe,hq,KRequest19.fullRefund,
    sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,← X.ext_card19 E all]
  dsimp only [A] at hc ⊢
  linarith only [hc]

end RegularIndex
end
end Tuza.ColorPlan


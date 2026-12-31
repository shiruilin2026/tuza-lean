import Tuza.RegularGrants

/-! # Ordinary designations with arbitrary regular neighbors -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests
variable (P : X.Plans) {U W Z : Edges V}

def CanRoute (P : X.Plans) (i : Fin (singleCount F)) : Prop :=
  ∃ (Q : X.Orders) (p : ℚ), X.totalOrders P Q + p ≤ 86 ∧
    C.WithConsent (X.entry i) (X.routed i Q) p

include h hi

theorem route_P (D : C.PatternP (X.entry i) T U) : X.CanRoute P i := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := D.rules
  refine ⟨Q,_,?_,D.pay (X.routed i Q) _ _ _ _ J.distinct
    (X.permit_full Q (fun c => hT c (.inl rfl)))
    (X.permit_full Q (fun c => hU c (.inl rfl)))⟩
  rw [X.permit_fee,X.permit_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

theorem route_O (D : C.PatternO (X.entry i) T) : X.CanRoute P i := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hA : X.routed i Q T = X.permit i T := X.permit_full Q fun c => hT c (.inl rfl)
  have hg := X.permit_gain i T
  rw [← hA] at hg
  refine ⟨Q,_,?_,D.pay (X.routed i Q) hg⟩
  push_cast
  linarith only [hQ]

theorem route_M (D : C.PatternM (X.entry i) T U W Z e r) : X.CanRoute P i := by
  let N := noneAllowed (ContactIndex V)
  rcases D.designation.2 with hZ|hT
  · obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    have hg : 13/2 ≤ (units N + units (onHeads (X.permit i W)) +
        units (onHeads (X.permit i Z)))/8 - 0 - X.designationFee i W false - X.designationFee i Z false := by
      rw [show units N = 0 from units_none]
      linarith only [X.permit_head i W,X.permit_head i Z]
    refine ⟨Q,_,?_,D.pay h (X.routed i Q) N _ _ _ _ _
      (fun _ _ h => False.elim h) (fun _ h => ⟨hW true (.inr rfl),h⟩)
      (fun _ h => ⟨hZ,hZ' true (.inr rfl),h⟩) hg⟩
    push_cast at hQ ⊢
    linarith only [hQ]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  have hg : 13/2 ≤ (units (X.permit i T) + units (onHeads (X.permit i W)) +
      units (onHeads N))/8 - X.designationFee i T true - X.designationFee i W false - 0 := by
    linarith only [X.permit_gain i T,X.permit_head i W,units_nonneg (onHeads N)]
  refine ⟨Q,_,?_,D.pay h (X.routed i Q) _ _ N _ _ _
    (fun b _ h => ⟨hT,hT' b (.inl rfl),h⟩) (fun _ h => ⟨hW true (.inr rfl),h⟩)
    (fun _ h => False.elim h) hg⟩
  push_cast at hQ ⊢
  linarith only [hQ]

theorem route_ordinary (D : C.Designations (X.entry i)) : X.CanRoute P i := by
  rcases D with ⟨_,_,D⟩|⟨_,D⟩|⟨_,_,_,_,_,_,D⟩
  · exact X.route_P h hi P D
  · exact X.route_O h hi P D
  exact X.route_M h hi P D

end
end Tuza.ColorPlan.RegularIndex

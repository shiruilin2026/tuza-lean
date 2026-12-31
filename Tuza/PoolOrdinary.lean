import Tuza.PoolGates

/-! # Ordinary designations facing regular neighbors and requests on heads -/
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

variable (L : Finset (Edges V))

include h hi

theorem pool_P (D : C.PatternP (X.entry i) T U) : X.CanPool P L i := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := D.rules
  refine ⟨Q,_,?_,D.pay (X.poolConsent L i Q) _ _ _ _ J.distinct
    (X.pool_full L Q (fun c => hT c (.inl rfl)))
    (X.pool_full L Q (fun c => hU c (.inl rfl)))⟩
  rw [X.pool_fee,X.pool_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

theorem pool_O (D : C.PatternO (X.entry i) T) : X.CanPool P L i := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hA : X.poolConsent L i Q T = X.poolGate L i T := X.pool_full L Q fun c => hT c (.inl rfl)
  have hg := X.pool_gain L i T
  rw [← hA] at hg
  refine ⟨Q,_,?_,D.pay (X.poolConsent L i Q) hg⟩
  push_cast
  linarith only [hQ]

theorem pool_M (D : C.PatternM (X.entry i) T U W Z e r)
    (hw : ¬X.Near L i W) (hz : ¬X.Near L i Z) : X.CanPool P L i := by
  let N := noneAllowed (ContactIndex V)
  rcases D.designation.2 with hZ|hT
  · obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    have hg : 13/2 ≤ (units N + units (onHeads (X.poolGate L i W)) +
        units (onHeads (X.poolGate L i Z)))/8 - 0 - X.designationFee i W false - X.designationFee i Z false := by
      rw [show units N = 0 from units_none]
      linarith only [X.pool_head L hw,X.pool_head L hz]
    refine ⟨Q,_,?_,D.pay h (X.poolConsent L i Q) N _ _ _ _ _
      (fun _ _ h => False.elim h) (fun _ h => ⟨hW true (.inr rfl),h⟩)
      (fun _ h => ⟨hZ,hZ' true (.inr rfl),h⟩) hg⟩
    push_cast at hQ ⊢
    linarith only [hQ]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  have hg : 13/2 ≤ (units (X.poolGate L i T) + units (onHeads (X.poolGate L i W)) +
      units (onHeads N))/8 - X.designationFee i T true - X.designationFee i W false - 0 := by
    linarith only [X.pool_gain L i T,X.pool_head L hw,units_nonneg (onHeads N)]
  refine ⟨Q,_,?_,D.pay h (X.poolConsent L i Q) _ _ N _ _ _
    (fun b _ h => ⟨hT,hT' b (.inl rfl),h⟩) (fun _ h => ⟨hW true (.inr rfl),h⟩)
    (fun _ h => False.elim h) hg⟩
  push_cast at hQ ⊢
  linarith only [hQ]

theorem pool_ordinary (D : X.PoolPatterns L i) : X.CanPool P L i := by
  rcases D with ⟨_,_,D⟩|⟨_,D⟩|⟨_,_,_,_,_,_,D,hw,hz⟩
  · exact X.pool_P h hi P L D
  · exact X.pool_O h hi P L D
  exact X.pool_M h hi P L D hw hz

end
end Tuza.ColorPlan.RegularIndex

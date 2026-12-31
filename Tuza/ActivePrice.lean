import Tuza.ActiveRoutes

/-! # Charging only selected P, O and M designations at 86 -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
variable (D : Finset (Edges V)) (L : GroupLaw V)


def activePrice (i : Fin (singleCount F)) :=
  if X.ActiveOK D L i then min 86 (X.poolPrice D i) else X.poolPrice D i

theorem active_le (i : Fin (singleCount F)) : X.activePrice D L i ≤ X.poolPrice D i := by
  unfold activePrice
  split
  · exact min_le_right _ _
  exact le_rfl

theorem active_bound (H : X.ActiveOK D L i) : X.activePrice D L i ≤ 86 := by
  rw [activePrice,ite_eq_left H]
  exact min_le_left _ _

include h hi

theorem active_P (A : C.PatternP (X.entry i) T U) (E : X.Cleared D i T)
    (H : X.Cleared D i U) : X.Assigned P D L i 86 := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := A.rules
  refine X.short_payment h P D L ?_ (A.pay (X.shortConsent D i Q) _ _ _ _ J.distinct
    (X.short_full D Q E (fun c => hT c (.inl rfl)))
    (X.short_full D Q H (fun c => hU c (.inl rfl))))
  rw [X.pool_fee,X.pool_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

theorem active_O (A : C.PatternO (X.entry i) T) (E : X.Cleared D i T) :
    X.Assigned P D L i 86 := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hA : X.shortConsent D i Q T = X.poolGate D i T :=
    X.short_full D Q E fun c => hT c (.inl rfl)
  have hg := X.pool_gain D i T
  rw [← hA] at hg
  refine X.short_payment h P D L ?_ (A.pay (X.shortConsent D i Q) hg)
  push_cast
  linarith only [hQ]

theorem active_M (A : C.PatternM (X.entry i) T U W Z e r) (H : C.AtM (X.entry i) e)
    (hw : ¬ X.Delegates D L i W)
    (hz : (SinglePartner F (X.entry i) Z ∧ ¬ X.Delegates D L i Z) ∨
      (SinglePartner F (X.entry i) T ∧ X.Cleared D i T)) :
    X.Assigned P D L i 86 := by
  let N := noneAllowed (ContactIndex V)
  have h₁ := X.M_indispensable h hi H (T := W) (by rw [A.lists]; simp)
  rcases hz with ⟨hZ,hZL⟩|⟨hT,hTE⟩
  · have h₂ := X.M_indispensable h hi H (T := Z) (by rw [A.lists]; simp)
    obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    have hg : 13/2 ≤ (units N + units (onHeads (X.permit i W)) +
        units (onHeads (X.permit i Z)))/8 - 0 - X.designationFee i W false - X.designationFee i Z false := by
      rw [show units N = 0 from units_none]
      linarith only [X.permit_head i W,X.permit_head i Z]
    refine X.active_payment h P D L ?_ (A.pay h (X.selective D L i Q) N _ _ _ _ _
      (fun _ _ h => False.elim h) (fun _ h => .inr ⟨⟨hW true (.inr rfl),h⟩,h₁,hw,rfl⟩)
      (fun _ h => ⟨hZ,.inr ⟨⟨hZ' true (.inr rfl),h⟩,h₂,hZL,rfl⟩⟩) hg)
    push_cast at hQ ⊢
    linarith only [hQ]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  have hg : 13/2 ≤ (units (X.poolGate D i T) + units (onHeads (X.permit i W)) +
      units (onHeads N))/8 - X.designationFee i T true - X.designationFee i W false - 0 := by
    linarith only [X.pool_gain D i T,X.permit_head i W,units_nonneg (onHeads N)]
  refine X.active_payment h P D L ?_ (A.pay h (X.selective D L i Q) _ _ N _ _ _
    (fun b _ h => ⟨hT,.inl ⟨⟨hT' b (.inl rfl),h⟩,hTE⟩⟩)
    (fun _ h => .inr ⟨⟨hW true (.inr rfl),h⟩,h₁,hw,rfl⟩)
    (fun _ h => False.elim h) hg)
  push_cast at hQ ⊢
  linarith only [hQ]

theorem assign_actual (H : X.ActiveOK D L i) : X.Assigned P D L i 86 := by
  rcases H with ⟨_,_,A,E,H⟩|⟨_,A,E⟩|⟨_,_,_,_,_,_,A,H,hw,hz⟩
  · exact X.active_P h hi P D L A E H
  · exact X.active_O h hi P D L A E
  exact X.active_M h hi P D L A H hw hz

theorem authorize_actual (H : X.ActiveOK ∅ L i) : X.Authorized P i 86 :=
  X.assigned_empty P L (X.assign_actual h hi P ∅ L H)

theorem assign_price (i : Fin (singleCount F)) : X.Assigned P D L i (X.activePrice D L i) := by
  have h₁ := X.contribute_assigned h P D L (X.contribute_price h hi P D i)
  unfold activePrice
  split
  · rename_i he
    rcases le_total (86:ℝ) (X.poolPrice D i) with hl|hl
    · rw [min_eq_left hl]
      exact X.assign_actual h hi P D L he
    rwa [min_eq_right hl]
  exact h₁

end
end Tuza.ColorPlan.RegularIndex

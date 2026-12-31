import Tuza.HeadBooks

/-! # Branch choices at an ordinary site opposite a group which may delegate on heads -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

open Tuza.Credits (Permission)
variable (D : Finset (Edges V)) (Q : X.Orders)

def Near (D : Finset (Edges V)) (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ j, j ≠ i ∧ X.entry j ∈ D ∧ ¬Disjoint T (X.entry j)

def poolType (i : Fin (singleCount F)) (T : Edges V) : Permission :=
  if X.ToRegular i T then .paid else if X.Near D i T then .tails else .mutual

def poolGate (i : Fin (singleCount F)) (T : Edges V) : Gate (ContactIndex V) :=
  issued (X.poolType D i T) (X.splitSide i T) T

def poolConsent (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ X.poolGate D i T b s

theorem pool_fee (i : Fin (singleCount F)) (T : Edges V) :
    (X.poolType D i T).fee = X.designationFee i T true := by
  unfold poolType designationFee
  split_ifs <;> norm_num [Permission.fee] <;> contradiction

theorem pool_full (H : ∀ b, X.fulfills i T Q b) :
    X.poolConsent D i Q T = issued (X.poolType D i T) (X.splitSide i T) T := by
  funext b s
  exact propext (and_iff_right (H b))

theorem pool_gain (i : Fin (singleCount F)) (T : Edges V) :
    11/2 ≤ units (X.poolGate D i T)/8 - X.designationFee i T true := by
  rw [poolGate,units_issue,← X.pool_fee D]
  linarith only [Credits.single_gain (X.poolType D i T)]

theorem pool_head (H : ¬X.Near D i T) :
    9/2 ≤ units (onHeads (X.poolGate D i T))/8 - X.designationFee i T false := by
  simpa only [permit,issuedType,poolGate,poolType,H,↓reduceIte] using X.permit_head i T

def PoolPatterns (i : Fin (singleCount F)) :=
  (∃ T U, C.PatternP (X.entry i) T U) ∨ (∃ T, C.PatternO (X.entry i) T) ∨
  (∃ T U W Z e r, C.PatternM (X.entry i) T U W Z e r ∧ ¬X.Near D i W ∧ ¬X.Near D i Z)

def CanPool (i : Fin (singleCount F)) : Prop :=
  ∃ (Q : X.Orders) (p : ℚ), X.totalOrders P Q + p ≤ 86 ∧
    C.WithConsent (X.entry i) (X.poolConsent D i Q) p

end
end Tuza.ColorPlan.RegularIndex

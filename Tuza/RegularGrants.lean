import Tuza.RegularTarget

/-! # Complementary draws away from regular contacts, priced orders at regular contacts -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans) {U : Edges V} (Q : X.Orders)

def issuedType (i : Fin (singleCount F)) (T : Edges V) : Permission :=
  if X.ToRegular i T then .paid else .mutual

def permit (i : Fin (singleCount F)) (T : Edges V) : Gate (ContactIndex V) :=
  issued (X.issuedType i T) (X.splitSide i T) T

def routed (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ X.permit i T b s

theorem permit_fee (i : Fin (singleCount F)) (T : Edges V) :
    (X.issuedType i T).fee = X.designationFee i T true := by
  by_cases ht : X.ToRegular i T <;> simp [issuedType,ht,designationFee,Permission.fee]

theorem permit_full (H : ∀ b, X.fulfills i T Q b) :
    X.routed i Q T = issued (X.issuedType i T) (X.splitSide i T) T := by
  funext b s
  exact propext (and_iff_right (H b))

theorem permit_gain (i : Fin (singleCount F)) (T : Edges V) :
    11/2 ≤ units (X.permit i T)/8 - X.designationFee i T true := by
  rw [permit,units_issue,← X.permit_fee]
  linarith only [Credits.single_gain (X.issuedType i T)]

theorem permit_head (i : Fin (singleCount F)) (T : Edges V) :
    9/2 ≤ units (onHeads (X.permit i T))/8 - X.designationFee i T false := by
  by_cases ht : X.ToRegular i T
  · have he : units (onHeads (X.permit i T)) = 72 := by
      rw [units,branches (fun b => 𝔼 s, Credits.bit (onHeads (X.permit i T) b s))]
      norm_num [onHeads,permit,issued,issuedType,ht,allow]
    rw [he]
    norm_num [designationFee,ht]
  have he : X.permit i T = splitRule (X.splitSide i) T := by
    simp [permit,issuedType,ht,splitRule]
  rw [he,split_heads]
  norm_num [designationFee,ht]

theorem fulfill_lift {ι : Type*} [Fintype ι] {B : ι → X.Orders} (l : ι)
    {b : Bool} (H : X.fulfills i T (B l) b) : X.fulfills i T (X.combineOrders B) b := by
  intro z e f r A w
  exact X.combineOrders_sub B l w z e b (H z e f r A w)

include h hi

theorem route_pair (i : Fin (singleCount F)) (T U : Edges V) (a b : Bool) :
    ∃ Q, X.totalOrders P Q ≤
        ((X.designationFee i T a + X.designationFee i U b : ℚ) : ℝ) ∧
      (∀ c, a = true ∨ c = true → X.fulfills i T Q c) ∧
      (∀ c, b = true ∨ c = true → X.fulfills i U Q c) := by
  obtain ⟨A,ha,hA⟩ := X.designation_order h hi P i T a
  obtain ⟨B,hb,hB⟩ := X.designation_order h hi P i U b
  let W : Bool → X.Orders := fun j => if j then A else B
  refine ⟨X.combineOrders W,?_,fun c hc => X.fulfill_lift (B := W) true (hA c hc),
    fun c hc => X.fulfill_lift (B := W) false (hB c hc)⟩
  refine (X.combineOrders_price P W).trans ?_
  rw [Fintype.sum_bool,Rat.cast_add]
  exact add_le_add ha hb

end
end Tuza.ColorPlan.RegularIndex

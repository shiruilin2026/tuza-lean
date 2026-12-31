import Tuza.Draft22Cover
import Tuza.ScarceOuter
import Tuza.RouteTail

/-! # §14. Permissions between the ordinary designations

The permission is attached to the actual contact, before any vertex
bits are read. Against P, a different designation gets heads and P
gets tails. Equal types use opposite halves of one contact draw.
Outside the family, a short designation gets tails. Long M instead
uses a heads permission supplied by its neighbor's rule.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

def isP (i : Fin (singleCount F)) : Prop :=
  ∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U

def beside (i : Fin (singleCount F)) (T : Edges V) (p : Prop) : Prop :=
  ∃ j ∈ D, j ≠ i ∧ ¬ Disjoint T (X.entry j) ∧ (isP X j ↔ p)

include h in
theorem beside_iff (H : C.Incidence (X.entry i) T e k)
    (hj : j ∈ D) (hn : j ≠ i) (hm : ¬Disjoint T (X.entry j)) (p : Prop) :
    beside X D i T p ↔ (isP X j ↔ p) := by
  refine ⟨?_,fun hp => ⟨j,hj,hn,hm,hp⟩⟩
  rintro ⟨l,_,hl,ht,hp⟩
  rwa [X.other_unique h H ht hl hm hn] at hp

def shortType (i : Fin (singleCount F)) (T : Edges V) : Permission :=
  if X.ToRegular i T then .paid
  else if beside X D i T (isP X i) then .mutual else .tails

def short (i : Fin (singleCount F)) (T : Edges V) : Gate (ContactIndex V) :=
  if ¬ isP X i ∧ ¬ X.ToRegular i T ∧ beside X D i T True then
    fun b _ => b = true
  else issued (shortType X D i T) (X.splitSide i T) T

theorem fee (i : Fin (singleCount F)) (T : Edges V) :
    (shortType X D i T).fee = X.designationFee i T true := by
  unfold shortType designationFee
  split_ifs <;> norm_num [Permission.fee] at *

theorem head_full : units (fun b (_ : Draw (ContactIndex V)) => b = true) = 72 := by
  rw [units, branches (fun b => 𝔼 _ : Draw (ContactIndex V), bit (b = true))]
  norm_num

theorem short_gain (i : Fin (singleCount F)) (T : Edges V) :
    11/2 ≤ units (short X D i T)/8 - X.designationFee i T true := by
  unfold short
  split
  · rename_i H
    rw [head_full]
    norm_num [designationFee,H.2.1]
  rw [units_issue,←fee X D]
  linarith only [Credits.single_gain (shortType X D i T)]

abbrev Supply (F : GroupFamily (Sym2 V)) :=
  Fin (singleCount F) → Edges V → Gate (ContactIndex V)

variable (U : Supply F)

def longGate (i : Fin (singleCount F)) (T : Edges V) : Gate (ContactIndex V) :=
  if X.ToRegular i T ∨ beside X D i T True then fun b _ => b = true
  else if beside X D i T False then splitRule (X.splitSide i) T else U i T

def Sufficient : Prop :=
  ∀ i ∈ D, ¬ isP X i → ∀ e, C.AtM (X.entry i) e →
    ∀ T ∈ C.basicTriangles e, ¬ X.ToRegular i T →
      ¬ beside X D i T True → ¬ beside X D i T False →
        36 ≤ units (onHeads (U i T))

theorem long_gain (hu : Sufficient X D U) (hd : i ∈ D) (hp : ¬ isP X i)
    (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e) :
    4 ≤ units (onHeads (longGate X D U i T))/8 - X.designationFee i T false := by
  unfold longGate
  split
  · have he : onHeads (fun b (_ : Draw (ContactIndex V)) => b = true) =
        (fun b _ => b = true) := by funext b s; simp [onHeads]
    rw [he,head_full]
    unfold designationFee
    split <;> norm_num
  rename_i hn
  push Not at hn
  split
  · rw [split_heads]; norm_num [designationFee,hn.1]
  rename_i ho
  simp only [designationFee,ite_eq_right hn.1]
  linarith only [hu i hd hp e A T ht hn.1 hn.2 ho]

def consent (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ OpenTriad G F T ∧
    (short X D i T b s ∨ (¬ isP X i ∧ (∃ e, C.AtM (X.entry i) e ∧ T ∈ C.basicTriangles e) ∧
      b = true ∧ longGate X D U i T b s))

theorem p_eq {Q : X.Orders} (hp : isP X i) (ho : OpenTriad G F T)
    (hf : ∀ b, X.fulfills i T Q b) :
    consent X D U i Q T = issued (shortType X D i T) (X.splitSide i T) T := by
  funext b s
  simp [consent,hp,ho,hf,short]

theorem o_eq {Q : X.Orders} (ho : OpenTriad G F T) (hf : ∀ b, X.fulfills i T Q b) :
    units (short X D i T) ≤ units (consent X D U i Q T) := by
  unfold units
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply expect_le_expect
  intro v _
  generalize heads v = b
  apply expect_le_expect
  intro s _
  by_cases hh : short X D i T b s
  · have hc : consent X D U i Q T b s := ⟨hf b,ho,.inl hh⟩
    simp [hc,hh]
  simp [hh,bit]
  split <;> norm_num

end Draft14
end
end Tuza.ColorPlan.RegularIndex

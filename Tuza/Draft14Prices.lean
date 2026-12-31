import Tuza.Draft14Permission

/-! # §14. Paying the ordinary designations at their prescribed prices
Regular requests are included at the sending end. A long M permission
is used only on heads, including when its other end is a regular site.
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

variable (U : Supply F)

def Row (i : Fin (singleCount F)) : Prop :=
  ∃ (Q : X.Orders) (p : ℚ), X.totalOrders P Q + p ≤ 86 ∧
    C.LocalConsent (X.entry i) (consent X D U i Q) p 12

include h hi in
theorem payP (hp : isP X i) : Row X P D U i := by
  obtain ⟨T,R,A,ht,hr⟩ := id hp
  obtain ⟨Q,hQ,hT,hR⟩ := X.route_pair h hi P i T R true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := A.rules
  refine ⟨Q,_,?_,A.local_pay _ _ _ _ _ J.distinct
    (p_eq X D U hp ht fun c => hT c (.inl rfl))
    (p_eq X D U hp hr fun c => hR c (.inl rfl))⟩
  rw [fee,fee]
  push_cast at hQ ⊢
  linarith only [hQ]

include h hi in
theorem payO (A : C.PatternO (X.entry i) T) (ht : OpenTriad G F T) : Row X P D U i := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hg : 11/2 ≤ units (consent X D U i Q T)/8 - X.designationFee i T true := by
    linarith only [short_gain X D i T,o_eq X D U (Q := Q) ht fun b => hT b (.inl rfl)]
  refine ⟨Q,_,?_,A.local_pay _ hg⟩
  push_cast
  linarith only [hQ]

theorem long_consent {Q : X.Orders} (hp : ¬ isP X i)
    (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e)
    (hf : X.fulfills i T Q true) (s : Draw (ContactIndex V))
    (hs : longGate X D U i T true s) :
    consent X D U i Q T true s :=
  ⟨hf,open_basic ht,.inr ⟨hp,⟨e,A,ht⟩,rfl,hs⟩⟩

include h hi in
theorem payM (hu : Sufficient X D U) (hd : i ∈ D) (hp : ¬ isP X i)
    (M : C.PatternM (X.entry i) T R W Z e r) (A : C.AtM (X.entry i) e)
    (ht : OpenTriad G F T) : Row X P D U i := by
  let N := noneAllowed (ContactIndex V)
  have hw : W ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hz : Z ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hn : ({T,R,W,Z} : Finset _).card * 3 ≤ 12 := by
    have := card_insert_le T ({R,W,Z} : Finset _)
    have := card_insert_le R ({W,Z} : Finset _)
    have : ({W,Z} : Finset _).card ≤ 2 := card_le_two
    omega
  rcases M.designation.2 with hZ|hT
  · obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    have hg : 13/2 ≤ (units N + units (onHeads (longGate X D U i W)) +
        units (onHeads (longGate X D U i Z)))/8 - 0 - X.designationFee i W false -
        X.designationFee i Z false := by
      rw [show units N = 0 from units_none]
      linarith only [long_gain X D U hu hd hp A hw,long_gain X D U hu hd hp A hz]
    have hr := M.pay h (consent X D U i Q) N _ _ _ _ _
      (fun _ _ h => False.elim h) (long_consent X D U hp A hw (hW true (.inr rfl)))
      (fun s h => ⟨hZ,long_consent X D U hp A hz (hZ' true (.inr rfl)) s h⟩) hg
    refine ⟨Q,_,?_,hr.on_list (M.named h) hn⟩
    push_cast at hQ ⊢
    linarith only [hQ]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  have hg : 13/2 ≤ (units (short X D i T) + units (onHeads (longGate X D U i W)) +
      units (onHeads N))/8 - X.designationFee i T true - X.designationFee i W false - 0 := by
    linarith only [short_gain X D i T,long_gain X D U hu hd hp A hw,units_nonneg (onHeads N)]
  have hr := M.pay h (consent X D U i Q) _ _ N _ _ _
    (fun b _ hh => ⟨hT,hT' b (.inl rfl),ht,.inl hh⟩)
    (long_consent X D U hp A hw (hW true (.inr rfl))) (fun _ h => False.elim h) hg
  refine ⟨Q,_,?_,hr.on_list (M.named h) hn⟩
  push_cast at hQ ⊢
  linarith only [hQ]

include h hi in
theorem ordinary (hu : Sufficient X D U) (hd : i ∈ D)
    (A : C.OuterDesignations (X.entry i)) : Row X P D U i := by
  by_cases hp : isP X i
  · exact payP X h hi P D U hp
  rcases A with A|⟨_,B,ho⟩|⟨_,_,_,_,_,_,M,B,ho⟩
  · exact (hp A).elim
  · exact payO X h hi P D U B ho
  exact payM X h hi P D U hu hd hp M B ho

end Draft14
end
end Tuza.ColorPlan.RegularIndex

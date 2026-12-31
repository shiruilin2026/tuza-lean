import Tuza.OrdinaryPayment

/-! # A single family of complementary permissions for all ordinary designations -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
variable {U W Z R : Finset (Sym2 V)} {p q d t : Sym2 V}
    {X Y L M : Event V} {I : Type*} [Fintype I] [DecidableEq I]

theorem WithConsent.mono {A : Consent I V} {p q : ℚ}
    (H : C.WithConsent S A p) (hp : p ≤ q) : C.WithConsent S A q := by
  obtain ⟨P,hP,hh⟩ := H
  exact ⟨P,hP.trans hp,hh⟩

abbrev ContactIndex (V : Type*) := Finset (Sym2 V)

def splitRule (d : ContactIndex V → Bool) : Consent (ContactIndex V) V :=
  fun T => issued .mutual (d T) T

theorem split_units (d : ContactIndex V → Bool) (T : ContactIndex V) :
    units (splitRule d T) = 58 := by
  rw [splitRule,units_issue]
  norm_num [Credits.Permission.prob]

theorem split_heads (d : ContactIndex V → Bool) (T : ContactIndex V) :
    units (onHeads (splitRule d T)) = 36 := by
  rw [units,branches (fun b => 𝔼 s, Credits.bit (onHeads (splitRule d T) b s))]
  simp only [onHeads,splitRule,issued,true_and,Bool.false_eq_true,false_and]
  rw [draw_mean T (fun t => Credits.bit (allow .mutual (d T) true t)),allow_mean]
  norm_num [fraction]

theorem PatternP.split (D : C.PatternP S T U) (d : ContactIndex V → Bool) :
    C.WithConsent S (splitRule d) 86 := by
  obtain ⟨_,_,_,⟨_,_,H⟩,_⟩ := D.rules
  exact (D.pay (splitRule d) .mutual .mutual (d T) (d U) H.distinct rfl rfl).mono
    (by norm_num [Credits.Permission.fee])

theorem PatternO.split (D : C.PatternO S T) (d : ContactIndex V → Bool) :
    C.WithConsent S (splitRule d) 86 :=
  (D.pay (splitRule d) (u := 0) (by rw [split_units]; norm_num)).mono (by norm_num)

include h

theorem PatternM.split (D : C.PatternM S T U W Z e r) (d : ContactIndex V → Bool) :
    C.WithConsent S (splitRule d) 86 := by
  let A := splitRule d
  rcases D.designation.2 with hZ|hT
  · refine (D.pay h A (noneAllowed _) (A W) (A Z) 0 0 0
      (fun _ _ h => False.elim h) (fun _ h => h) (fun _ h => ⟨hZ,h⟩) ?_).mono (by norm_num)
    unfold A
    rw [units_none,split_heads,split_heads]
    norm_num
  refine (D.pay h A (A T) (A W) (noneAllowed _) 0 0 0
    (fun _ _ h => ⟨hT,h⟩) (fun _ h => h) (fun _ h => False.elim h) ?_).mono (by norm_num)
  unfold A
  rw [split_units,split_heads]
  linarith only [units_nonneg (onHeads (noneAllowed (ContactIndex V)))]

theorem Designations.split (D : C.Designations S) (d : ContactIndex V → Bool) :
    C.WithConsent S (splitRule d) 86 := by
  rcases D with ⟨_,_,D⟩|⟨_,D⟩|⟨_,_,_,_,_,_,D⟩
  · exact D.split d
  · exact D.split d
  exact D.split h d

end
end Tuza.ColorPlan

import Tuza.BroadFrames

/-! # The ordinary strong and fan pairs in §5 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def MarkPair (C : ColorPlan G F) (a b x : V) : Prop :=
  ((∃ u, C.HasBasicTip a x u) ∧ (∃ i, C.MarkedReserve s(a,x) i) ∧ Two (C.HasBasicTip b x)) ∨
  ((∃ v, C.HasBasicTip b x v) ∧ (∃ i, C.MarkedReserve s(b,x) i) ∧ Two (C.HasBasicTip a x))

def OrdinaryPair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.BroadPair a b x ∨ C.MarkPair a b x

theorem MarkPair.flip (P : C.MarkPair a b x) : C.MarkPair b a x := Or.symm P

theorem MarkPair.gap (P : C.MarkPair a b x) : C.OrdinaryGap a b x := .inr P

theorem OrdinaryPair.flip (P : C.OrdinaryPair a b x) : C.OrdinaryPair b a x :=
  P.imp BroadPair.flip MarkPair.flip

end Tuza.ColorPlan

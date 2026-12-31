import Tuza.ReservedPair
import Tuza.FanGap

/-! # Local data for the remaining types of strong singles in §5 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

/-- The first demand is the unique short demand of a medium single.
The extra marks are needed only when the two basic lists together
have two tips. -/
structure MediumFirst (C : ColorPlan G F) (a b x : V) : Prop where
  short : ∃ u, FixedTip (C.HasBasicTip a x) u
  long : Two (C.HasBasicTip b x)
  bases : Two (C.BaseKey s(a,x))
  large : Three (C.HasBasicTip b x) ∨ Three (C.BaseKey s(a,x))
  shared : ∀ u, C.HasBasicTip a x u → C.HasBasicTip b x u →
    Three (C.HasBasicTip b x) ∨ Two (C.HasMarkedTip b x)

def InputlessBlock (C : ColorPlan G F) (i : PageGroup (Sym2 V)) : Prop :=
  ∀ d ∈ C.zone i, ∀ f, ¬ C.Calls f d

structure ReserveData (C : ColorPlan G F) (a b x : V) : Prop where
  empty : ¬ ∃ u, C.HasBasicTip a x u
  long : Three (C.HasBasicTip b x)
  marks : Two (fun i => C.MarkedReserve s(a,x) i ∧ C.InputlessBlock i)

theorem ReserveData.first (A : C.ReserveData a b x) : C.ReservedFirst a b x := by
  obtain ⟨i,j,hi,hj,hne⟩ := A.marks
  exact ⟨A.empty,A.long,i,j,hi.1,hj.1,hne⟩

def AllPair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.OrdinaryPair a b x ∨ C.ReserveData a b x ∨ C.ReserveData b a x ∨
    C.MediumFirst a b x ∨ C.MediumFirst b a x

theorem AllPair.flip (A : C.AllPair a b x) : C.AllPair b a x := by
  unfold AllPair at *
  rcases A with A|A|A|A|A
  · exact .inl A.flip
  · exact .inr (.inr (.inl A))
  · exact .inr (.inl A)
  · exact .inr (.inr (.inr (.inr A)))
  · exact .inr (.inr (.inr (.inl A)))

theorem AllPair.cases (A : C.AllPair a b x) :
    C.NonbasePair a b x ∨ C.MediumFirst a b x ∨ C.MediumFirst b a x := by
  rcases A with A|A|A|A
  · exact .inl (.inl A)
  · exact .inl (.inr (.inl A.first))
  · exact .inl (.inr (.inr A.first))
  · exact .inr A

end Tuza.ColorPlan

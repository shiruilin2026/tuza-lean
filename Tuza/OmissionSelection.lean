import Tuza.Medium

/-! # Local conditions for all selected omissions in Lemma 5.1 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure OmissionSelection (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop where
  localFacts : C.OmittedSet E
  one : ∀ S, {S} ∈ F → (S ∩ E).card ≤ 1
  lists : ∀ ⦃a b x⦄, {tri a b x} ∈ F → s(a,b) ∈ E → C.AllPair a b x

end Tuza.ColorPlan

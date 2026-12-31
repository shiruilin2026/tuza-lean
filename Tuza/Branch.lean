import Tuza.Paired

/-! # The two remaining candidates at a dispensable incidence -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}

structure Branch (C : ColorPlan G F) (S : Finset (Sym2 V)) (s₀ : S)
    (p : S → Finset (Sym2 V)) (κ f r d : S → Sym2 V) : Prop where
  single : {S} ∈ F
  trans : C.Transversal S p κ
  blue : ∀ i, f i ∈ C.blue
  red : ∀ i, C.Red (r i)
  tag : ∀ i, C.Tag (r i) (κ i)
  eq : ∀ i, p i = {i.val,f i,r i}
  calls : ∀ i, i ≠ s₀ → C.Calls (f i) (d i)
  paired : ∀ i, i ≠ s₀ → ∀ j, j ≠ s₀ → i ≠ j → C.Paired (d i) (d j) ∧ Apart (f i) (f j)

end Tuza.ColorPlan

import Tuza.DispUnique

/-! # A single supporting two distinct dispensable basic contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


def ManyDisp (C : ColorPlan G F) (S : Edges V) : Prop :=
  ∃ e ∈ S, ∃ T ∈ C.basicTriangles e, ∃ U ∈ C.basicTriangles e,
    T ≠ U ∧ C.Dispensable S T ∧ C.Dispensable S U

end
end Tuza.ColorPlan

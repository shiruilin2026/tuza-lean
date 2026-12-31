import Tuza.DoubleOmissions
import Tuza.PairFan

/-! # Simultaneous omission of unused edges and fan edges

On ordinary singles the basic lists have lengths at least two and
three in either order. On fans only their fixed short tips and the
three long options are used. The two crosses may be loose.
-/
namespace Tuza
open Finset Sym2 Components
namespace ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure BasicSelection (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop where
  localFacts : C.OmittedSet E
  one : ∀ S, {S} ∈ F → (S ∩ E).card ≤ 1
  lists : ∀ ⦃a b x⦄, {tri a b x} ∈ F → s(a,b) ∈ E → C.BasicPair a b x

namespace BasicSelection
variable (L : C.BasicSelection E)
include L h hinj

theorem multiple : C.MultipleExclusions E := by
  refine L.localFacts.by_frames h hinj L.one ?_ ?_
  · intro a b c x y z M
    exact M.no_three_basic h L.localFacts (L.lists M.abx M.ab) (L.lists M.bcz M.bc)
      (L.lists M.acy M.ac).flip
  · intro a b c x y M
    exact M.no_basic_pair h hinj L.localFacts (L.lists M.abx M.ab) (L.lists M.acy M.ac)

theorem exposed {T} (ht : T ∈ triangles G) (hm : ¬ Disjoint T (core F))
    (hd : Disjoint T (core F \ E)) :
    ∃ a b u, T = tri a b u ∧ s(a,b) ∈ E ∧
      ((∃ i ∈ books (F \ C.B), s(a,b) ∈ closings G i) ∨
        ∃ i j, C.OrdinaryChoice a b u i j) :=
  L.localFacts.exposed h hinj (L.multiple h hinj) ht hm hd

end BasicSelection
end ColorPlan

theorem NormalBlocks.basic_saving {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {B O : GroupFamily (Sym2 V)} {C : ColorPlan G (B ∪ O)}
    {E Q : Finset (Sym2 V)} (N : NormalBlocks G O B) (hi : C.DistinctInputs)
    (L : C.BasicSelection E) (hp : C.PaysChoices E Q) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card +
      E.card ≤ 13 * packingNumber G + Q.card :=
  N.repairs_thirteen (L.localFacts.repair N.optimal hi
    (L.multiple N.optimal hi) hp)

end Tuza

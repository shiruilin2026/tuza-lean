import Tuza.AllCycle
import Tuza.AllPairChord
import Tuza.PairAll
import Tuza.OmissionSelection
import Tuza.DoubleOmissions

/-! # Lemma 5.1 for all four kinds of selected omissions -/
namespace Tuza
open Finset Sym2 Components
namespace ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace OmissionSelection
variable (L : C.OmissionSelection E)
include L h hinj

theorem multiple : C.MultipleExclusions E := by
  refine L.localFacts.by_frames h hinj L.one ?_ ?_
  · intro a b c x y z M
    have A := L.lists M.abx M.ab
    have B := L.lists M.bcz M.bc
    have D := (L.lists M.acy M.ac).flip
    by_cases hn : C.NoChords x y z
    · exact M.no_all_cycle h hn L.localFacts hinj A B D
    · exact M.no_all_chord h hinj L.localFacts A B D hn
  · intro a b c x y M
    exact M.no_all_pair h hinj L.localFacts (L.lists M.abx M.ab) (L.lists M.acy M.ac)

theorem exposed {T} (ht : T ∈ triangles G) (hm : ¬ Disjoint T (core F))
    (hd : Disjoint T (core F \ E)) :
    ∃ a b u, T = tri a b u ∧ s(a,b) ∈ E ∧
      ((∃ i ∈ books (F \ C.B), s(a,b) ∈ closings G i) ∨
        ∃ i j, C.OrdinaryChoice a b u i j) :=
  L.localFacts.exposed h hinj (L.multiple h hinj) ht hm hd

end OmissionSelection
end ColorPlan

theorem NormalBlocks.all_saving {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {B O : GroupFamily (Sym2 V)} {C : ColorPlan G (B ∪ O)}
    {E Q : Finset (Sym2 V)} (N : NormalBlocks G O B) (hi : C.DistinctInputs)
    (L : C.OmissionSelection E) (hp : C.PaysChoices E Q) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card +
      E.card ≤ 13 * packingNumber G + Q.card :=
  N.repairs_thirteen (L.localFacts.repair N.optimal hi
    (L.multiple N.optimal hi) hp)

end Tuza

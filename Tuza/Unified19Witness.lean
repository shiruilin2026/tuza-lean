import Tuza.Unified19Reduced

/-! # A remaining unpaired D' request into the main group has an exterior addition -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

variable [Nonempty V]

include h in
theorem unpaid_external19 {g p : Sym2 V} (hu : i ∈ X.openClaims X.paidGZD19)
    (A : C.ThirdGrowth (X.entry i) e f g k) (hg : C.fullTriangles g = ∅)
    (hb : (C.baseTriangles f).card ≤ 1) (B : C.Primary f p k)
    (hp : SinglePartner F (X.entry i) {f,p,k}) :
    ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
      (U ∉ X.mainGroup ∨ ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
        C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f) := by
  obtain ⟨U,hU,hne,hm⟩ := hp
  have hu' : p ∈ U := by
    obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hm
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hne (singleton_injective (h.feasible.owner hU A.single
        (show a ∈ support {U} by simpa using ha') (by simpa using A.second))))
    · exact ha'
    exact False.elim (B.outer (mem_union_left _ (IsFeasible.single_sub hU ha')))
  refine ⟨U,⟨A.single,hU,A.second,hu',B.outer,B.triangle⟩,?_⟩
  by_cases hs : U ∈ X.mainGroup
  case neg => exact .inl hs
  right
  have hex : ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F := by
    by_contra hn
    exact (X.openGZD19.mp hu).2 ⟨e,f,g,k,p,A,B,hg,hb,hn,⟨U,hs⟩,hu'⟩
  obtain ⟨q,d,t,J,ho⟩ := hex
  have hp : SinglePartner F (X.entry i) {f,p,k} := ⟨U,hU,hne,hm⟩
  exact ⟨_,_,_,J,ho,A.same_rule h B hp hg hb J ho⟩

end RegularIndex
end
end Tuza.ColorPlan

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]

theorem unpaid_witness19 (h : ¬ Bound49 G) :
    ∃ i ∈ X.openClaims X.fullMixed21,
      ¬ Nonempty (X.MainD19 (X.entry i)) ∧ 0 < X.fallbackUnits i := by
  have hu := N.reducedGZD19_obstruction hb hm X hi hr h
  have hp : 0 < X.unitsAfter21 X.paidGZD19 := by omega
  by_contra! hn
  have hz : X.unitsAfter21 X.paidGZD19 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨hm,hd⟩ := X.openGZD19.mp hi
    exact Nat.eq_zero_of_le_zero (hn i hm ⟨fun z => hd ⟨z⟩⟩)
  omega

end NormalBlocks
end
end Tuza

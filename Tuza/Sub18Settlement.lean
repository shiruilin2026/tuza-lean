import Tuza.Sub18Hit

/-! # Cost and coverage of the two simultaneous substitutions on the actual graph -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
namespace RestrictedPair
variable {N L : C.Nomination} {Z : C.Short19Request}
    (P : RestrictedPair N L Z) (Y : C.ScarceTable) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (hr : Y.rate Z.dest = .C4)
    (U : C.MarkBuy) {K : C.BlockKit} {σ : C.B → Fin 3}
    {T : Edges V} {e k : Sym2 V}

include h hi hr
theorem purchase (hu : P.Needs U) :
    ∃ (W : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound W t 8 2 ∧
      C.tallyWeight t ≤ 80 + Substitution.cost L.a P.y ∧
      Protected N L Z Y (fun b σ c => U b σ c ∪ W b σ c) := by
  obtain ⟨W,hw,hp,hd⟩ :=
    Substitution.local_purchase h P.mixed P.light P.diff U hu
  refine ⟨_,fun b σ c => ((W b σ c).card : ℝ) + (Y.keepC4 Z.dest b σ c).card,?_,?_,P.protect Y h hi hr U W hd⟩
  · exact (hw.union (Y.keep_bound Z.dest)).relax le_rfl (by norm_num)
  rw [C.tally_add,add_comm]
  exact add_le_add (Y.keep_price h Z.dest) hp

omit h hi hr [Fintype V] in
theorem saving_cap (u v : V) :
    80 + Substitution.cost u v ≤ (14 + 28 + 27/4 + 86 : ℝ) - 13/4 := by
  by_cases hv : u = v
  · rw [hv,Substitution.cost_same]; norm_num
  rw [Substitution.cost_fresh hv]; norm_num

end RestrictedPair

end
end Tuza.ColorPlan


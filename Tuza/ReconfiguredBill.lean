import Tuza.MoveSettlement

/-! # Comparison with coordinated purchases and reconfigurations (§22) -/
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

variable {R : Edges V} (M : C.Moves E R) (hi : C.DistinctInputs)
    (A : C.Corrections K) (H : A.Buys R)
include M hi H

include hm
def reconfigured_bill (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    {K : C.BlockKit} {R E : Edges V} (M : C.Moves E R) (hi : C.DistinctInputs)
    (A : C.Corrections K) (H : A.Buys R)
    (b : Bool) (_i : Fin 1) (x : Signs.Cube (Fintype.card V)) : PaidCover (triangles G) :=
  ⟨A.purchases (C.reconfigured E) b (Cut.color x),N.moved_cover hb hm K M hi A H b _,
    A.outlay (C.reconfigured E) b (Cut.color x),A.outlay_bound _ _ _⟩

theorem mean_reconfigured (b : Bool) :
    meanBill (a := 0) (N.reconfigured_bill hb hm M hi A H b) =
    (𝔼 c, ((K.initial (C.reconfigured E) b A.pairs c).card : ℝ)) + (𝔼 c, A.count b c) := by
  have he : (𝔼 x : Signs.Cube (Fintype.card V), A.outlay (C.reconfigured E) b (Cut.color x)) =
      𝔼 c, A.outlay (C.reconfigured E) b c :=
    Fintype.expect_equiv ((Fintype.equivFin V).symm.arrowCongr (Equiv.refl Bool)) _ _
      fun _ => rfl
  simp only [meanBill,reconfigured_bill,Fintype.expect_const,he]
  simp only [ColorPlan.Corrections.outlay,expect_add_distrib]

theorem weighted_reconfigured :
    72 * meanBill (a := 0) (N.reconfigured_bill hb hm M hi A H true) +
    44 * meanBill (a := 0) (N.reconfigured_bill hb hm M hi A H false) ≤
      348 * ((books (B ∪ O)).card : ℝ) + 174 * singleCount (B ∪ O) -
        58 * C.release.card - 44 * (inputless G O B).card + (A.weight - 36 * C.specialSingles.card - 36 * E.card) := by
  rw [N.mean_reconfigured hb hm K M hi A H,N.mean_reconfigured hb hm K M hi A H]
  have hh := N.heads_initial hb K (E := C.reconfigured E) (M.all_sub N.optimal hi) A.pairs
  rw [ColorPlan.reconfigured,card_union_of_disjoint (M.separate N.optimal),
    C.chooseAll.count_bases N.optimal hi,Nat.cast_add] at hh
  unfold ColorPlan.reconfigured
  unfold ColorPlan.Corrections.weight
  linarith only [hh,N.tails_initial hb K (bases C.chooseAll.selected ∪ E) A.pairs]

end NormalBlocks
end
end Tuza

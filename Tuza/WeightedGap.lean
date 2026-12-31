import Tuza.Settled
import Tuza.FinalOmissions

/-! # The weighted inequality before the last price comparison

The two covers exist without any budget assumption. Keeping the slack
here allows partial classifications to yield unconditional estimates.
-/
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

include hm
theorem correction_inequality (M : C.SpecialBooks J) (A : ColorPlan.Corrections K)
    (R : Repairs G (B ∪ O)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      58 * C.release.card + 44 * (inputless G O B).card + 36 * J.card +
      44 * ((R.omitEdges.card : ℝ) - R.buy.card) ≤
    392 * (packingNumber G : ℝ) + 44 * (supplement G (B ∪ O)).card +
      A.weight - 86 * singleCount (B ∪ O) := by
  have hd := (Nat.cast_le (α := ℝ)).mpr (R.six N.optimal)
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hd he hs
  have hl (b) : (coveringNumber G : ℝ) ≤ meanBill (a := 0) (N.correction_bill hb hm M A b) :=
    meanBill_lower _
  rw [deficit_eq N.optimal]
  change 160 * (coveringNumber G : ℝ) + 128 * ((packingNumber G - (B ∪ O).card : ℕ) : ℝ)
    + _ + _ + _ + _ ≤ _
  linarith only [hd,he,hs,hl true,hl false,N.weighted_correction hb hm K M A]

end NormalBlocks
end
end Tuza

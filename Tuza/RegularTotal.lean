import Tuza.RegularAverage

/-! # The regular contribution to the weighted comparison (Lemma 12.1)

The deterministic side uses genuine omissions and purchases of graph
edges. The other side is the expected size of the two correction sets,
scaled by 72 and 44. Incoming transfers count only at enabled sites.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (Q : X.Orders)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def expected : ℝ := ∑ w, P.law w *
  (72 * (X.totalMean K Q w true : ℝ) + 44 * X.totalMean K Q w false)

theorem paid (hf : IsFeasible (triangles G) F) :
    X.expected K P Q = ∑ s, X.avgCost K P Q s := by
  unfold expected avgCost
  rw [sum_comm (f := fun s w => P.law w * (X.bill K Q s w : ℝ))]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum,← Rat.cast_sum,X.bill_total K Q w hf]
  push_cast
  rfl

include h hi

theorem regular_ledger :
    X.expected K P Q + (X.sites.card : ℝ) / 4 ≤
      86 * (X.sites.card : ℝ) + 44 * (∑ s, (1 - P.p s)) + ∑ s, X.avgIn P Q s := by
  have ht := sum_le_sum (s := univ) (fun s _ => X.per_single K P Q s h hi)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,
    ← mul_sum] at ht
  rw [X.paid K P Q h.feasible]
  linarith only [ht]

/-- The deterministic correction may simultaneously omit additional
edges. The additional net saving remains available for other sites. -/
theorem regular_with (L : Credits.RepairLists G F X.owner X.left X.right) :
    let R := L.repairs P
    30 * (X.sites.card : ℝ) + (X.sites.card : ℝ) / 4 +
      44 * ((L.otherOmit.card : ℝ) - L.otherBuy.card) ≤
    44 * ((R.omitEdges.card : ℝ) - R.buy.card) +
      (116 * (X.sites.card : ℝ) - X.expected K P Q) + ∑ s, X.avgIn P Q s := by
  intro R
  have hs : (∑ s, (1 - P.p s)) ≤ (P.omitted.card : ℝ) - P.bought.card := P.saving
  linarith only [X.regular_ledger K P Q h hi,hs,L.net P]

/-- Lemma 12.1 with the quarter-unit refinement and the cutoff at 15. -/
theorem overlap_regular :
    let R := (X.lists h hi).repairs P
    30 * (X.sites.card : ℝ) + (X.sites.card : ℝ) / 4 ≤
    44 * ((R.omitEdges.card : ℝ) - R.buy.card) +
      (116 * (X.sites.card : ℝ) - X.expected K P Q) + ∑ s, X.avgIn P Q s := by
  have hu := X.regular_with K P Q h hi (X.lists h hi)
  rw [show (X.lists h hi).otherOmit = ∅ from rfl,
      show (X.lists h hi).otherBuy = ∅ from rfl,card_empty,Nat.cast_zero,
      sub_self,mul_zero,add_zero] at hu
  exact hu

end
end Tuza.ColorPlan.RegularIndex

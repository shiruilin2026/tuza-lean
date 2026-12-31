import Tuza.Unified21Selection

/-! # Exact receipts for late customers

The two-recipient G customers save at least 4.5 scaled units. A new
customer saves at least 7.5, since at least one recipient belongs to
Y or K. Retain the exact refund if several requests use the same page. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V]
open MixedReceipts

def mixedOutlay21 : ℝ := 115/2 * X.soloGroup21.card + 86 * X.repeated21.card
def mixedTerms21 : ℝ := X.soloGroup21.card + 3/2 * X.repeated21.card
def mixedCredit21 : ℝ := 9/2 * X.soloGroup21.card +
    3 * (fans X.requests21).card + KRequest19.refund (book X.requests21)

theorem mixed_lower21 :
    9/2 * X.gGroup21.card + 15/2 * X.extraG21.card ≤ X.mixedCredit21 := by
  have ho := (Nat.cast_le (α := ℝ)).mpr
    (X.mixed_external21.trans (MixedReceipts.outside_count X.requests21))
  rw [Nat.cast_add] at ho
  rw [mixedCredit21,X.solo_card21,Nat.cast_add]
  linarith only [ho,KRequest19.refund_lower (book X.requests21),
    Nat.cast_nonneg (α := ℝ) (KRequest19.books (book X.requests21)).card]

theorem mixed_rate21 :
    X.mixedOutlay21 + 9 * Fintype.card (fans X.requests21) +
    12 * Fintype.card (rest X.requests21) - KRequest19.refund (book X.requests21) +
    X.mixedCredit21 ≤ 86 * X.mixedGroup21.card := by
  have hc := congrArg (Nat.cast : ℕ → ℝ) (count X.requests21)
  simp only [Nat.cast_add,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
    Nat.cast_mul,Nat.cast_ofNat] at hc
  rw [mixedOutlay21,mixedCredit21,X.mixed_card21,Nat.cast_add,
    Fintype.card_coe,Fintype.card_coe]
  linarith only [hc]

theorem mixed_terms21 : X.mixedTerms21 ≤ 2 * X.mixedGroup21.card := by
  rw [mixedTerms21,X.mixed_card21,Nat.cast_add]
  linarith only [Nat.cast_nonneg (α := ℝ) X.soloGroup21.card,
    Nat.cast_nonneg (α := ℝ) X.repeated21.card]

include h hi in
theorem mixed_account21 :
    ∃ U, LatePair.RequestAccount C X.mixedGroup21 U X.mixedOutlay21 X.mixedTerms21 ∧
      ∀ T ∈ U, (∃ i, (y X.requests21 i).contact = T) ∨
        ∃ j, (book X.requests21 j).contact = T := by
  obtain ⟨U,hU,hr⟩ := MainPair21.submit X.senders21 (q := 115/2)
    (fun i => (X.solo21 i).local_payment h hi)
  have hg : LatePair.Account C X.repeated21 :=
    LatePair.pay_repeated h hi _ _ X.labels21.valid
  refine ⟨U,hU.extend_closed hg X.solo_outside21,?_⟩
  intro T hT
  obtain ⟨j,rfl⟩ := hr T hT
  exact MixedReceipts.routed X.requests21 j

end
end Tuza.ColorPlan.RegularIndex

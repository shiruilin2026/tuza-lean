import Tuza.LocalReceiptBills
import Tuza.CriticalPages

/-! # Integer rounding and the local obstructions that would survive all the receipts -/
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

def receiptCredit (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) : ℕ :=
  40 * X.receiptSavings.card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
  16 * X.zSites19.card + 42 * X.dSites19.card +
  176 * (C.release.card + (inputless G O B).card - (supplement G (B ∪ O)).card)

theorem receipt_count_estimate :
    640 * coveringNumber G + 512 * deficit (triangles G) + receiptCredit O B X ≤
      1568 * packingNumber G + 120 * X.receiptPending.card := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold receiptCredit
  push_cast [Nat.cast_sub hd]
  linarith only [(N.receipt_bills hb hm X hi).estimate,X.receipt_bounds.2.2.2]

theorem receipt_rounding (hc : 120 * X.receiptPending.card ≤ 31 + receiptCredit O B X) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.receipt_count_estimate hb hm X hi hr
  omega

theorem receipt_obstruction (h : ¬ Bound49 G) :
    32 + 512 * deficit (triangles G) + receiptCredit O B X ≤
      120 * X.receiptPending.card := by
  have := N.receipt_count_estimate hb hm X hi hr
  unfold Bound49 at h
  omega

theorem surviving_claim (h : ¬ Bound49 G) :
    ∃ i ∈ X.residual19, i ∉ X.zSites19 ∧ NearAnchor G (X.entry i) ∧
      (X.ClaimObstruction i ∨ ∃ e ∈ X.entry i, 8 ≤ ((triangles G).filter (e ∈ ·)).card) := by
  have := N.receipt_obstruction hb hm X hi hr h
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < X.receiptPending.card by omega)
  exact ⟨i,X.receipt_sub hi',fun hz => (mem_sdiff.mp hi').2 (mem_union_left _ hz),
    X.local_claim_near N.optimal hi (mem_sdiff.mp hi').1⟩

theorem receipt_funded (hc : 120 * X.receiptPending.card ≤ receiptCredit O B X) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold receiptCredit at ha
  push_cast [Nat.cast_sub hd] at ha
  apply N.receipt_criterion hb hm X hi
  linarith only [ha,X.receipt_bounds.2.2.2]

end NormalBlocks
end
end Tuza


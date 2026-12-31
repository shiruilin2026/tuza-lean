import Tuza.LocalReceiptGap
import Tuza.LocalSharedSolution

/-! # Lemma 23.1 with the joint §18–20 account and the exact remaining excess -/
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

omit hr in
theorem receipt_bills :
    PaperBills G (B ∪ O) (X.receiptGap - (10 * X.receiptSavings.card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders X.total19 ⊆ X.outsiders X.paidSitesAll := by
    rw [X.otherSites19]
    exact sdiff_subset
  have H := X.collect_local_claims P K X.total19 (X.selectedRule L) (q := X.jointPrice)
    (fun i hu => X.claim_expand N.optimal P K L (X.joint_prices N.optimal hi P K L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local N.optimal hi P K X.total19
    (X.selectedRule L) (q := X.jointPrice)
    (p := X.mainPrice + (82 * X.zGroup19.card + 151/2 * X.dGroup19.card)) X.sub19
    (fun R HF => X.receipts_DZ N.optimal hi P K X.zChoice19 X.dChoice19 L X.separate19
      X.outside19 _ R HF (fun i hu => X.outside_scarce i (ho hu))) H
  apply N.repair_bills hb hm K X hi A R hA hl
  unfold ColorPlan.RegularIndex.mainPrice at hp
  rw [X.totalCard19,X.all_card,X.main_card,X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.receipt_shortfall N.optimal hi]

omit hr in
theorem receipt_criterion (hp : X.receiptGap ≤ 10 * X.receiptSavings.card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.receipt_bills hb hm X hi).mono (by linarith only [hp])

theorem receipt_count (hc : 120 * X.receiptPending.card ≤ 40 * X.receiptSavings.card +
    X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
    16 * X.zSites19.card + 42 * X.dSites19.card) :
    PaperBills G (B ∪ O) 0 := by
  have hd := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at ha
  apply N.receipt_criterion hb hm X hi
  linarith only [X.receipt_bounds.2.2.2,hd,ha]

theorem receipt_empty (he : X.receiptPending = ∅) : PaperBills G (B ∪ O) 0 := by
  apply N.receipt_count hb hm X hi hr
  rw [he,card_empty,mul_zero]
  exact Nat.zero_le _

end NormalBlocks
end
end Tuza


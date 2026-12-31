import Tuza.ReceiptSolution

/-! # Mixed payment form of Lemma 23.1 and the integer obstruction -/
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
theorem mixed_bills :
    PaperBills G (B ∪ O) (X.outstandingGap - (10 * X.retainedSavings.card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.mixed_solution N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

omit hr in
theorem mixed_criterion (hp : X.outstandingGap ≤ 10 * X.retainedSavings.card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + 9/2 * X.gSites21.card +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.mixed_bills hb hm X hi).mono (by linarith only [hp])

def mixedCredit (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    (X : C.RegularIndex) : ℕ :=
  40 * X.retainedSavings.card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
  16 * X.zSites19.card + 42 * X.dSites19.card + 18 * X.gSites21.card +
  176 * (C.release.card + (inputless G O B).card - (supplement G (B ∪ O)).card)

theorem mixed_count_estimate :
    640 * coveringNumber G + 512 * deficit (triangles G) + mixedCredit O B X ≤
      1568 * packingNumber G + 120 * X.outstanding.card := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold mixedCredit
  push_cast [Nat.cast_sub hd]
  linarith only [(N.mixed_bills hb hm X hi).estimate,X.outstanding_bounds.2.2.2]

theorem mixed_rounding (hc : 120 * X.outstanding.card ≤ 31 + mixedCredit O B X) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.mixed_count_estimate hb hm X hi hr
  omega

theorem mixed_obstruction (h : ¬ Bound49 G) :
    32 + 512 * deficit (triangles G) + mixedCredit O B X ≤
      120 * X.outstanding.card := by
  have := N.mixed_count_estimate hb hm X hi hr
  unfold Bound49 at h
  omega

theorem surviving_mixed_claim (h : ¬ Bound49 G) :
    ∃ i ∈ X.remainder21, i ∉ X.zSites19 ∧ NearAnchor G (X.entry i) ∧
      (X.ClaimObstruction i ∨ ∃ e ∈ X.entry i, 8 ≤ ((triangles G).filter (e ∈ ·)).card) := by
  have := N.mixed_obstruction hb hm X hi hr h
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < X.outstanding.card by omega)
  exact ⟨i,X.outstanding_after hi',fun hz => (mem_sdiff.mp hi').2 (mem_union_left _ (mem_union_left _ hz)),
    X.local_claim_near N.optimal hi (X.outstanding_local hi')⟩

theorem mixed_funded (hc : 120 * X.outstanding.card ≤ mixedCredit O B X) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold mixedCredit at ha
  push_cast [Nat.cast_sub hd] at ha
  apply N.mixed_criterion hb hm X hi
  linarith only [ha,X.outstanding_bounds.2.2.2]

end NormalBlocks
end
end Tuza


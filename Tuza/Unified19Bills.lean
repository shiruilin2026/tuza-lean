import Tuza.Unified19Solution
import Tuza.ReceiptMixedBills

/-! # Conditional form of Lemma 23.1 with explicit prices for Y and K -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O : GroupFamily (Sym2 V)} {C : ColorPlan G F}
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

section
variable {I J : Type*} [Fintype I] [Fintype J]
    (Yreq : I → C.KRequest19 X.fanMembers) (Kreq : J → C.KRequest19 X.shortMembers)
    (hy : ∀ i, (Yreq i).dest.val ∈ X.fanMembers)
variable (E : Finset (Edges V)) (he : E ⊆ X.pendingOutside19.image X.entry)
variable {U0 : Finset (Edges V)} {q n δ : ℝ}
    (A0 : ColorPlan.LatePair.RequestAccount C E U0 q n)
    (hs : ∀ T ∈ U0, (∃ i, (Yreq i).contact = T) ∨ ∃ j, (Kreq j).contact = T)
    (hn : n ≤ 2 * E.card)
    (hq : q + 9 * Fintype.card I + 12 * Fintype.card J - ColorPlan.KRequest19.refund Kreq + δ ≤ 86 * E.card)

include hy he A0 hs hn hq

omit hr in
theorem unified_bills_full :
    PaperBills G (B ∪ O) (X.openClaimsGap E - (10 * (X.discounted E).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + δ) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.unified_solution_full N.optimal hi P K Yreq Kreq hy E he A0 hs hn hq
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

omit hr in
theorem unified_criterion_full (hp : X.openClaimsGap E ≤ 10 * (X.discounted E).card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + δ +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.unified_bills_full hb hm X hi Yreq Kreq hy E he A0 hs hn hq).mono (by linarith only [hp])


end

variable {I J : Type*} [Fintype I] [Fintype J]
    (Yreq : I → C.KRequest19 X.fanMembers) (Kreq : J → C.KRequest19 X.shortMembers)
    (hy : ∀ i, (Yreq i).dest.val ∈ X.fanMembers)
variable (E : Finset (Edges V)) (he : E ⊆ X.residual19.image X.entry)
variable {U0 : Finset (Edges V)} {q n δ : ℝ}
    (A0 : ColorPlan.LatePair.RequestAccount C E U0 q n)
    (hs : ∀ T ∈ U0, (∃ i, (Yreq i).contact = T) ∨ ∃ j, (Kreq j).contact = T)
    (hn : n ≤ 2 * E.card)
    (hq : q + 9 * Fintype.card I + 12 * Fintype.card J - ColorPlan.KRequest19.refund Kreq + δ ≤ 86 * E.card)

include hy he A0 hs hn hq

omit hr in
theorem unified_bills :
    PaperBills G (B ∪ O) (X.openClaimsGap E - (10 * (X.discounted E).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + δ) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.unified_solution N.optimal hi P K Yreq Kreq hy E he A0 hs hn hq
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

omit hr in
theorem unified_criterion (hp : X.openClaimsGap E ≤ 10 * (X.discounted E).card +
    (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
    4 * X.zSites19.card + 21/2 * X.dSites19.card + δ +
    44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :
    PaperBills G (B ∪ O) 0 :=
  (N.unified_bills hb hm X hi Yreq Kreq hy E he A0 hs hn hq).mono (by linarith only [hp])

end NormalBlocks
end
end Tuza

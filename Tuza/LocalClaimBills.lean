import Tuza.AnchorLocal
import Tuza.RepairBills
import Tuza.LocalMarkClaim
import Tuza.LocalSharedSolution

/-! # Lemma 23.1 with outside requests on the common register and supplement savings -/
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
theorem local_joint_bills (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ P K (L : C.KLabels X.shortMembers),
      X.LocalJointClaims P K X.paidSitesAll (X.selectedRule L)
        (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    PaperBills G (B ∪ O) (X.balanceGap X.paidSitesAll q - X.extraCredit -
      (X.sites.card : ℝ)/4 - 6 * X.moveSites.card - 3/2 * X.fanMembers.card -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local N.optimal hi P K X.paidSitesAll
    (X.selectedRule L) (q := q) (p := X.mainPrice) X.all_sub
    (fun R => X.care_all_local N.optimal hi P K R L) (Hq P K L)
  apply N.repair_bills hb hm K X hi A R hA hl
  unfold ColorPlan.RegularIndex.mainPrice at hp
  rw [X.all_card,X.main_card] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp]

omit hr in
theorem local_claim_bills (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ P K (L : C.KLabels X.shortMembers), ∀ i ∈ X.outsiders X.paidSitesAll,
      X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule L) i (q i)) :
    PaperBills G (B ∪ O) (X.balanceGap X.paidSitesAll q - X.extraCredit -
      (X.sites.card : ℝ)/4 - 6 * X.moveSites.card - 3/2 * X.fanMembers.card -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) :=
  N.local_joint_bills hb hm X hi q fun P K L =>
    X.collect_local_claims P K X.paidSitesAll (X.selectedRule L) (q := q) (Hq P K L)

end NormalBlocks
end
end Tuza


import Tuza.ReceiptAfter

/-! # Late single groups and the remaining outside claims on a single draw -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)


variable [Nonempty V]

def lateClients := X.gGroup21 ∪ X.repeated21
def outstanding := X.openClaims X.lateClients
def outstandingGap := X.openClaimsGap X.lateClients
def retainedSavings := X.discounted X.lateClients

theorem late_clients_sub : X.lateClients ⊆ X.residual19.image X.entry :=
  union_subset X.gSub21 (X.repeated_sub21.trans (image_mono _ (filter_subset _ _)))

theorem outstanding_after : X.outstanding ⊆ X.remainder21 := X.openClaims_after _
theorem outstanding_local : X.outstanding ⊆ X.localClaimPending := sdiff_subset

theorem outstanding_bounds :
    0 ≤ X.outstandingGap ∧ X.outstandingGap ≤ X.remainingDebt21 ∧
      X.outstandingGap ≤ X.receiptGap ∧ X.outstandingGap ≤ 30 * X.outstanding.card :=
  X.openClaims_bounds _

include h hi

theorem all_mixed (K : C.BlockKit) (L : C.KLabels X.shortMembers)
    (R' : ∀ i, C.TicketSite (X.entry i))
    (HF : X.Flat (X.outsiders (X.totalAfter21 X.lateClients)) R') :
    X.LocalCarePages P K (X.totalAfter21 X.lateClients) (X.selectedRule L)
      (X.claimList (X.outsiders (X.totalAfter21 X.lateClients)) R')
      (X.mainPrice + (86 * X.lateClients.card - 9/2 * X.gGroup21.card +
        82 * X.zGroup19.card + 151/2 * X.dGroup19.card) +
        ∑ i ∈ X.outsiders (X.totalAfter21 X.lateClients), ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * (X.totalAfter21 X.lateClients).card) := by
  obtain ⟨U,hu,hr⟩ := G21Site.submit h hi X.gChoice21
  let R (j : X.gGroup21 × Bool) := (X.gChoice21 j.1).request j.2
  have hd := X.post_disjoint21 X.repeated_sub21
  have ha := LatePair.pay_repeated h hi _ _ X.labels21.valid
  refine X.receipt_mixed h hi P K R' R X.lateClients X.late_clients_sub
    (hu.extend_closed ha hd) ?_ ?_ ?_ L HF
  · intro T ht
    obtain ⟨i,b,hb⟩ := hr T ht
    exact ⟨(i,b),hb⟩
  · rw [lateClients,card_union_of_disjoint hd,Nat.cast_add]
    change (X.gGroup21.card : ℝ) + 3/2 * X.repeated21.card ≤ _
    linarith only [Nat.cast_nonneg (α := ℝ) X.gGroup21.card,Nat.cast_nonneg (α := ℝ) X.repeated21.card]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat,
    lateClients,card_union_of_disjoint hd,Nat.cast_add]
  unfold repeated21
  linarith

include P in
theorem mixed_solution (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        9/2 * X.gSites21.card + 10 * X.retainedSavings.card ≤
       86 * (singleCount F : ℝ) + (X.outstandingGap + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 X.lateClients) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.late_unselected _ X.late_clients_sub]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 X.lateClients) (X.selectedRule L)
    (q := X.jointPrice)
    (fun i hu => X.claim_expand h P K L (X.joint_prices h hi P K L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 X.lateClients)
    (X.selectedRule L) (q := X.jointPrice) (X.subAfter21 h hi _ X.late_clients_sub)
    (X.all_mixed h hi P K L) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.cardAfter21 h hi _ X.late_clients_sub,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19,X.cardG21] at hp
  simp only [Nat.cast_add] at hp
  unfold retainedSavings outstandingGap
  linarith only [hp,X.openClaims_shortfall h hi _ X.late_clients_sub]

end
end Tuza.ColorPlan.RegularIndex


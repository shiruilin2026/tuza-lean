import Tuza.Unified19Mixed
import Tuza.ReceiptAfter

/-! # Global rounded bill for an arbitrary funded batch of Y, K or scarce requests -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

variable {I J : Type*} [Fintype I] [Fintype J]
    (Yreq : I → C.KRequest19 X.fanMembers) (Kreq : J → C.KRequest19 X.shortMembers)
    (hy : ∀ i, (Yreq i).dest.val ∈ X.fanMembers)

section
variable (E : Finset (Edges V)) (he : E ⊆ X.pendingOutside19.image X.entry)
variable {U0 : Finset (Edges V)} {q n δ : ℝ}
    (A0 : LatePair.RequestAccount C E U0 q n)
    (hs : ∀ T ∈ U0, (∃ i, (Yreq i).contact = T) ∨ ∃ j, (Kreq j).contact = T)
    (hn : n ≤ 2 * E.card)
    (hq : q + 9 * Fintype.card I + 12 * Fintype.card J - KRequest19.refund Kreq + δ ≤ 86 * E.card)

include h hi hy he A0 hs hn hq


include P in
theorem unified_solution_full [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card ≤
       86 * (singleCount F : ℝ) + (X.openClaimsGap E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected _ he]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.jointPrice)
    (fun i hu => X.claim_expand h P K L (X.joint_prices h hi P K L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.jointPrice) (X.wideSub19 _ he)
    (fun R' HF => X.unified_mixed_full h hi P K R' Yreq Kreq hy E he A0 hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 _ he,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.wide_shortfall19 h hi _ he]

end

variable (E : Finset (Edges V)) (he : E ⊆ X.residual19.image X.entry)
variable {U0 : Finset (Edges V)} {q n δ : ℝ}
    (A0 : LatePair.RequestAccount C E U0 q n)
    (hs : ∀ T ∈ U0, (∃ i, (Yreq i).contact = T) ∨ ∃ j, (Kreq j).contact = T)
    (hn : n ≤ 2 * E.card)
    (hq : q + 9 * Fintype.card I + 12 * Fintype.card J - KRequest19.refund Kreq + δ ≤ 86 * E.card)

include h hi hy he A0 hs hn hq

include P in
theorem unified_solution [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card ≤
       86 * (singleCount F : ℝ) + (X.openClaimsGap E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  X.unified_solution_full h hi P K Yreq Kreq hy E (he.trans (image_mono _ (X.residual_sub19 h hi)))
    A0 hs hn hq

end
end Tuza.ColorPlan.RegularIndex



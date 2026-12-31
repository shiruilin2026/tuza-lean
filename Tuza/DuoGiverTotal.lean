import Tuza.DuoGiverPaid
import Tuza.UnsharedReserve

/-! # Reserve estimates with a discount for independent givers -/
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
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))


include h hi

theorem independent_team_givers : X.Team K P X.independentSites (fun _ _ _ _ => False)
    (86 * X.independentSites.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) := by
  let B := X.givers \ X.outsiders X.paidSitesAll
  let R := B.image X.entry
  have hR : R ⊆ X.independentSites := by
    intro S hs
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hs
    exact X.giver_paid h hi (mem_sdiff.mp hi').1 (mem_sdiff.mp hi').2
  have hcard : R.card = B.card := card_image_of_injective _ X.entry.injective
  let p (S : Edges V) : ℝ := 86 - if S ∈ R then 37/2 else 0
  have hs : (∑ S ∈ X.independentSites, p S) =
      86 * X.independentSites.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card := by
    unfold p
    rw [sum_sub_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hR,
      sum_const,sum_const,hcard,nsmul_eq_mul,nsmul_eq_mul]
    unfold B
    ring
  rw [←hs]
  apply X.individual_team P K p
  intro S hS
  unfold p
  by_cases hu : S ∈ R
  · rw [ite_eq_left hu,show (86:ℝ) - 37/2 = 135/2 by norm_num]
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    exact X.giver_independent_cost h hi K (mem_sdiff.mp hi').1 (mem_sdiff.mp hi').2
  rw [ite_eq_right hu,sub_zero]
  obtain ⟨hS,hI⟩ := mem_filter.mp hS
  obtain ⟨i,_,rfl⟩ := mem_image.mp hS
  exact X.pay_independent h hi K hI

theorem reserve_net_cheap [Nonempty V] (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke)
    (HF : X.Flat (X.outsiders X.paidSitesAll) R') :
    X.CarePages P K X.paidSitesAll (X.reserveSelected L N)
      (X.claimList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card + ∑ i ∈ X.outsiders X.paidSitesAll, ((R' i).netFee : ℝ)) := by
  obtain ⟨q,hq,hA⟩ := X.reserve_main h hi P K (X.outsiders X.paidSitesAll) R' HF X.outside_scarce L N
  refine ⟨fun w => 86 * X.independentSites.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.CareTeam K P X.mainGroup (X.reserveSelected L N w)
      (X.claimList (X.outsiders X.paidSitesAll) R') (q w) := by
    obtain ⟨A,Q,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care h P K (X.independent_team_givers h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  exact H'

end
end Tuza.ColorPlan.RegularIndex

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

theorem sweep_reserve_cheap_network (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ K P (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke),
      X.SweepJoint P K X.paidSitesAll (X.reserveSelected L M) (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card +
      37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q := by
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨M⟩ := L'.group_exists
  have ht := N.sweep_estimate hb hm X hi hr X.paidSitesAll q (p := X.mainPrice - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) X.all_sub
    (fun K P R => X.reserve_net_cheap N.optimal hi P K R L' M) (fun K P => Hq K P L' M)
  unfold ColorPlan.RegularIndex.mainPrice at ht
  rw [X.all_card,X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

open ColorPlan.RegularIndex

theorem sweep_reserve_cheap_total (q : Fin (singleCount (B ∪ O)) → ℝ) (M : Contract C) (hs : Stationary M)
    (hu : ∀ K P (Z : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers Z.red Z.spoke),
      ∀ i ∈ X.uSites, X.SweepClaim K P X.paidSitesAll (X.uSelected Z N') M i (q i))
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 365/4 ≤ q i)
    (H : ∀ K P (Z : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers Z.red Z.spoke),
      ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N') M i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card +
      37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q :=
  N.sweep_reserve_cheap_network hb hm X hi hr q (fun K P L N' =>
    X.sweep_reserve_u_joint N.optimal hi K P M L N' q hs (hu K P L N') hd (H K P L N'))

end NormalBlocks
end
end Tuza

import Tuza.UnsharedFineTeam
import Tuza.DuoCheapCostly

/-! # Global prices with the cheaper heads and light tickets -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

theorem sweep_fine_sub (H : X.FineSweep K P X.paidSitesAll (X.uSelected L' N) M i z) :
    X.FineSweep K P X.paidSitesAll (X.reserveSelected L' N) M i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro v w
  refine ⟨(hA v w).1,?_⟩
  intro b σ c s T e k I hd hn hh
  rcases (hA v w).2 b σ c s T e k I hd hn hh with hx|hx|hx|⟨hf,hg⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  have hz := (hg ht).2
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN] at hz ⊢
    exact hz.imp_right fun hm hu => hm (X.d_sub L' N (X.reserve_sub L' N hu))
  rw [ite_eq_right hN] at hz ⊢
  exact hz

include h hi

theorem sweep_fine_joint (q : Fin (singleCount F) → ℝ) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 2939/32 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 181/2 ≤ q i)
    (H : ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.NetClaim K P X.paidSitesAll (X.reserveSelected L' N) M i (q i)) :
    X.FineJoint P K X.paidSitesAll (X.reserveSelected L' N)
      (∑ i ∈ X.outsiders X.paidSitesAll, q i) := by
  apply X.contracts_fine P K _ _ M q
  intro i hut
  by_cases hiu : i ∈ X.uSites
  · obtain ⟨hm,hq⟩ := hu i hiu
    exact X.sweep_fine_sub K P M L' N (X.fine_u_site h hi K P M L' N hiu hm hq)
  apply X.fine_of_sweep K P _ _ M
  by_cases hx : i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)
  · obtain ⟨hm,hq⟩ := hd i hx.1 hiu hx.2
    exact X.sweep_outside h K P _ _ M hiu hs (X.reserve_costly_net h hi K P L' N hut M hx.2 hm hq)
  exact X.sweep_outside h K P _ _ M hiu hs (H i hut hiu hx)

end
end Tuza.ColorPlan.RegularIndex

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

theorem fine_net_cheap [Nonempty V] (L : C.KLabels X.shortMembers)
    (N : ShortGrouping X.shortMembers L.red L.spoke)
    (HF : X.Flat (X.outsiders X.paidSitesAll) R') :
    X.CarePages P K X.paidSitesAll (X.reserveSelected L N)
      (X.claimList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card + ∑ i ∈ X.outsiders X.paidSitesAll, ((R' i).fineFee : ℝ)) := by
  obtain ⟨q,hq,hA⟩ := X.fine_main h hi P K (X.outsiders X.paidSitesAll) R' HF X.outside_scarce L N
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

theorem sweep_fine_network (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ K P (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke),
      X.FineJoint P K X.paidSitesAll (X.reserveSelected L M) (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card +
      37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q := by
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨M⟩ := L'.group_exists
  have ht := N.fine_estimate hb hm X hi hr X.paidSitesAll q (p := X.mainPrice - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) X.all_sub
    (fun K P R => X.fine_net_cheap N.optimal hi P K R L' M) (fun K P => Hq K P L' M)
  unfold ColorPlan.RegularIndex.mainPrice at ht
  rw [X.all_card,X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

open ColorPlan.RegularIndex

theorem sweep_fine_independent_total (q : Fin (singleCount (B ∪ O)) → ℝ) (M : Contract C) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 2939/32 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 181/2 ≤ q i)
    (H : ∀ K P (Z : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers Z.red Z.spoke),
      ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N') M i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card + 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q :=
  N.sweep_fine_network hb hm X hi hr q (fun K P L N' =>
    X.sweep_fine_joint N.optimal hi K P M L N' q hs hu hd (H K P L N'))

theorem sweep_fine_total (q : Fin (singleCount (B ∪ O)) → ℝ) (M : Contract C) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 2939/32 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 181/2 ≤ q i)
    (H : ∀ K P (Z : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers Z.red Z.spoke),
      ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N') M i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q :=
  by linarith only [N.sweep_fine_independent_total hb hm X hi hr q M hs hu hd H,
    Nat.cast_nonneg (α := ℝ) (X.givers \ X.outsiders X.paidSitesAll).card]

end NormalBlocks
end
end Tuza

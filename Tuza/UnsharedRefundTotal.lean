import Tuza.UnsharedRefundJoint
import Tuza.UnsharedRefundNetwork

/-! # The reserve network with an outside payer for every released base -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (D : Finset (Edges V))
variable (q : Fin (singleCount F) → ℝ)

include h hi

theorem refund_solution (K : C.BlockKit) {L : JointDraw V → GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.RefundPages P K D L (X.claimList (X.outsiders D) R) p)
    (Hq : X.RefundJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.balanceGap D q + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.close_refund h hi P K D L H (q := q)
    Hq
  have ht := X.pool_rest h hi K ha
  have hY : X.outside P (X.asExtra A) + X.totalOrders P Q ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.balanceGap D q +
        p - 86 * D.card := by
    rw [X.outside_mark]
    linarith only [hp,X.team_count h hi D q hd]
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi ht
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K Q h hi ht w π σ,R,
    fun c _ he hc => mem_union_right _ (hr σ c _ he hc),?_⟩
  have hl := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold totalOrders at hY
  linarith only [h₁,h₂,h₃,hl,hR,hw,hY]

open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

include h hi

theorem sweep_reserve_refund_joint (q : Fin (singleCount F) → ℝ) (hs : Stationary M)
    (hM : X.SponsorsReleases X.paidSitesAll M)
    (hu : ∀ i ∈ X.uSites, X.SweepClaim K P X.paidSitesAll (X.uSelected L' N) M i (q i))
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 365/4 ≤ q i)
    (H : ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        X.NetClaim K P X.paidSitesAll (X.reserveSelected L' N) M i (q i)) :
    X.RefundJoint P K X.paidSitesAll (X.reserveSelected L' N)
      (∑ i ∈ X.outsiders X.paidSitesAll, q i) := by
  apply X.contracts_refund P K _ _ M q hM
  intro i hut
  by_cases hiu : i ∈ X.uSites
  · exact X.sweep_reserve_sub K P M L' N (X.sweep_d_sub K P M L' N (hu i hiu))
  by_cases hx : i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)
  · apply X.sweep_reserve_sub K P M L' N
    obtain ⟨hm,hq⟩ := hd i hx.1 hiu hx.2
    exact X.sweep_outside h K P _ _ M hiu hs (X.direct_net K P _ _ M
      (X.d_costly h hi L' N hut K P hx.2 hq) hm)
  exact X.sweep_outside h K P _ _ M hiu hs (H i hut hiu hx)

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

theorem refund_estimate (D : Finset (Edges V)) (q : Fin (singleCount (B ∪ O)) → ℝ) {L : ColorPlan.RegularIndex.JointDraw V → ColorPlan.RegularIndex.GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ K P, ∀ R : ∀ i, C.TicketSite (X.entry i), X.RefundPages P K D L (X.claimList (X.outsiders D) R) p)
    (Hq : ∀ K P, X.RefundJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap D q + p - 86 * D.card := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hw⟩ := X.refund_solution N.optimal hi P D q K hd (H K P) (Hq K P)
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  linarith only [hc,hw,hs]


variable [Nonempty V]

theorem sweep_reserve_refund_network (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ K P (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke),
      X.RefundJoint P K X.paidSitesAll (X.reserveSelected L M) (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card +
      14 * C.release.card + 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q := by
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨M⟩ := L'.group_exists
  have ht := N.refund_estimate hb hm X hi hr X.paidSitesAll q (p := X.mainPrice - 14 * C.release.card - 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card) X.all_sub
    (fun K P R => X.refund_net_cheap N.optimal hi P K R L' M) (fun K P => Hq K P L' M)
  unfold ColorPlan.RegularIndex.mainPrice at ht
  rw [X.all_card,X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

open ColorPlan.RegularIndex

theorem sweep_reserve_refund_total (q : Fin (singleCount (B ∪ O)) → ℝ) (M : Contract C) (hs : Stationary M)
    (hM : X.SponsorsReleases X.paidSitesAll M)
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
      14 * C.release.card + 37/2 * (X.givers \ X.outsiders X.paidSitesAll).card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q :=
  N.sweep_reserve_refund_network hb hm X hi hr q (fun K P L N' =>
    X.sweep_reserve_refund_joint N.optimal hi K P M L N' q hs hM (hu K P L N') hd (H K P L N'))

end NormalBlocks
end
end Tuza

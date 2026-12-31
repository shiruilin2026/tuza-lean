import Tuza.DuoRoutedTotal
import Tuza.DuoMultipleRouted
import Tuza.SupplyBalance

/-! # Adding the routed multiple sites to the sponsorship estimate -/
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

def RoutedMultiple (i : Fin (singleCount F)) : Prop :=
  ∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧
    C.fullTriangles s(u,v) = ∅ ∧ (C.exteriorBases s(v,x)).card = 1 ∧
    (C.exteriorBases s(u,x)).card = 2

include h hi

theorem routed_multiple_net (hout : i ∈ X.outsiders X.paidSitesAll)
    (hy : X.RoutedMultiple i) (hm : ∀ w s b c T, ¬M i w s b c T) (hq : 94 ≤ z) :
    X.NetClaim K P X.paidSitesAll (X.dSelected L' N) M i z := by
  obtain ⟨u,v,x,he,A,hg,hx,hy⟩ := hy
  obtain ⟨R,Q,A,hp,hA,hR⟩ := (X.multiple_routed h hi L' N hout he A hx hy K P hg).2.1 M hm
  exact ⟨R,Q,A,hp.trans hq,hA,hR⟩

theorem routed_multiple_assisted (E : Edges V) (hout : i ∈ X.outsiders X.paidSitesAll)
    (hy : X.RoutedMultiple i) :
    X.Assisted K P X.paidSitesAll (X.dSelected L' N) E i
      (if releasedEdges C ⊆ E then 58 else 94) := by
  split
  · rename_i hE
    obtain ⟨u,v,x,he,A,hg,hx,hy⟩ := hy
    obtain ⟨R,Q,A,hp,hA,hR⟩ := (X.multiple_routed h hi L' N hout he A hx hy K P hg).2.2
    apply X.assist_shared K P _ _
    refine ⟨R,Q,A,hp,?_,hR⟩
    intro w b σ c s T e k I hd hn hh
    exact (hA w b σ c s T e k I hd hn hh).imp_left
      (fun ⟨a,ha,ht⟩ => ⟨a,hE ha,ht⟩)
  exact X.assist_net K P _ _ (X.routed_multiple_net h hi K P _ L' N hout hy
    (fun _ _ _ _ _ => id) le_rfl)

theorem routed_multiple_given (hout : i ∈ X.outsiders X.paidSitesAll)
    (hy : X.RoutedMultiple i) {E : Edges V} {R : SiteSet F}
    (he : E ⊆ C.blue) (hr : R ⊆ X.doubleGivers)
    (hj : j ∈ X.outsiders X.paidSitesAll) (hn : i ∉ R)
    (hq : (if releasedEdges C ⊆ E then 58 else 94) + X.publicCharge E R j i ≤ z) :
    X.NetClaim K P X.paidSitesAll (X.dSelected L' N) (X.giveContract E R j) i z := by
  obtain ⟨R,Q,A,hp,hA,hR⟩ := X.public_assist h hi K P _ E R he hr hj hn
    (X.routed_multiple_assisted h hi K P L' N E hout hy)
  exact ⟨R,Q,A,hp.trans hq,hA,hR⟩

theorem sweep_dm_joint (q : Fin (singleCount F) → ℝ) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 371/4 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 365/4 ≤ q i)
    (hmul : ∀ i ∈ X.claimPending, i ∈ X.outsiders X.paidSitesAll → i ∉ X.uSites →
        ¬C.DuoExpensive (X.entry i) → X.RoutedMultiple i →
        X.NetClaim K P X.paidSitesAll (X.dSelected L' N) M i (q i))
    (H : ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        ¬(i ∈ X.claimPending ∧ X.RoutedMultiple i) →
        X.NetClaim K P X.paidSitesAll (X.selectedRule L') M i (q i)) :
    X.SweepJoint P K X.paidSitesAll (X.dSelected L' N)
      (∑ i ∈ X.outsiders X.paidSitesAll, q i) := by
  apply X.contracts_sweep P K _ _ M q
  intro i hut
  by_cases hiu : i ∈ X.uSites
  · obtain ⟨hm,hq⟩ := hu i hiu
    exact X.sweep_d_sub K P M L' N (X.sweep_u_site h hi K P M L' N hiu hm hq)
  by_cases hx : i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)
  · obtain ⟨hm,hq⟩ := hd i hx.1 hiu hx.2
    exact X.sweep_outside h K P _ _ M hiu hs (X.direct_net K P _ _ M
      (X.d_costly h hi L' N hut K P hx.2 hq) hm)
  by_cases hm : i ∈ X.claimPending ∧ X.RoutedMultiple i
  · exact X.sweep_outside h K P _ _ M hiu hs
      (hmul i hm.1 hut hiu (fun hd => hx ⟨hm.1,hd⟩) hm.2)
  exact X.sweep_d_sub K P M L' N (X.sweep_u_sub K P M L' N
    (X.sweep_outside h K P _ _ M hiu hs (H i hut hiu hx hm)))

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

open ColorPlan.RegularIndex

theorem sweep_dm_total (q : Fin (singleCount (B ∪ O)) → ℝ) (M : Contract C) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 371/4 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬M i w s b c T) ∧ 365/4 ≤ q i)
    (hmul : ∀ i ∈ X.claimPending, i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
        X.RoutedMultiple i → (∀ w s b c T, ¬M i w s b c T) ∧ 94 ≤ q i)
    (H : ∀ K P (Z : C.KLabels X.shortMembers), ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        ¬(i ∈ X.claimPending ∧ X.RoutedMultiple i) →
        X.NetClaim K P X.paidSitesAll (X.selectedRule Z) M i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q :=
  N.sweep_d_network hb hm X hi hr q (fun K P L N' =>
    X.sweep_dm_joint N.optimal hi K P M L N' q hs hu hd
      (fun i ht hout hiu hx hy => by
        obtain ⟨hfree,hprice⟩ := hmul i ht hiu hx hy
        exact X.routed_multiple_net N.optimal hi K P M L N' hout hy hfree hprice)
      (H K P L))

theorem sweep_dm_given (q : Fin (singleCount (B ∪ O)) → ℝ) {E : Edges V} {R : SiteSet (B ∪ O)}
    {j : Fin (singleCount (B ∪ O))} (he : E ⊆ C.blue) (hr' : R ⊆ X.doubleGivers)
    (hj : j ∈ X.outsiders X.paidSitesAll)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬X.giveContract E R j i w s b c T) ∧ 371/4 ≤ q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) →
        (∀ w s b c T, ¬X.giveContract E R j i w s b c T) ∧ 365/4 ≤ q i)
    (hmul : ∀ i ∈ X.claimPending, i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
        X.RoutedMultiple i → i ∉ R ∧
          (if releasedEdges C ⊆ E then 58 else 94) + X.publicCharge E R j i ≤ q i)
    (H : ∀ K P (Z : C.KLabels X.shortMembers), ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
        ¬(i ∈ X.claimPending ∧ C.DuoExpensive (X.entry i)) →
        ¬(i ∈ X.claimPending ∧ X.RoutedMultiple i) →
        X.NetClaim K P X.paidSitesAll (X.selectedRule Z) (X.giveContract E R j) i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q :=
  N.sweep_d_network hb hm X hi hr q (fun K P L N' =>
    X.sweep_dm_joint N.optimal hi K P (X.giveContract E R j) L N' q
      (fun _ _ _ _ _ _ _ H => H) hu hd
      (fun i ht hout hiu hx hy => by
        obtain ⟨hfree,hprice⟩ := hmul i ht hiu hx hy
        exact X.routed_multiple_given N.optimal hi K P L N' hout hy he hr' hj hfree hprice)
      (H K P L))

theorem supply_dm_estimate {E : Edges V} {R : SiteSet (B ∪ O)}
    (he : E ⊆ C.blue) (hR : R ⊆ X.doubleGivers)
    (he' : R.Nonempty → releasedEdges C ⊆ E)
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j))
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (hmul : ∀ i ∈ X.claimPending, i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      X.RoutedMultiple i → (if releasedEdges C ⊆ E then 58 else 94) ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → ¬X.RoutedMultiple i →
      X.Assisted K P X.paidSitesAll (X.selectedRule L) E i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + 17 * R.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + X.publicCost E R := by
  have hdis := X.double_disjoint N.optimal hi R hR
  let q' i := q i + X.publicCharge E R j i
  have hp := N.sweep_dm_given hb hm X hi hr (X.supplyPrice R q')
    he hR (X.supply_out hj)
    (by
      intro i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [supplyPrice,ite_eq_left (X.u_pending hiu),show q' i = q i + X.publicCharge E R j i from rfl, publicCharge,ite_eq_right hn,add_zero]
      exact ⟨X.public_empty E R hn (disjoint_left.mp hdis (X.u_pending hiu)),hu i hiu⟩)
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [supplyPrice,ite_eq_left hut,show q' i = q i + X.publicCharge E R j i from rfl, publicCharge,ite_eq_right hn,add_zero]
      exact ⟨X.public_empty E R hn (disjoint_left.mp hdis hut),hd i hut hiu hx⟩)
    (by
      intro i hut hiu hx hy
      refine ⟨disjoint_left.mp hdis hut,?_⟩
      rw [supplyPrice,ite_eq_left hut,show q' i = q i + X.publicCharge E R j i from rfl,
        ← add_assoc]
      exact add_le_add (hmul i hut hiu hx hy) le_rfl)
    (by
      intro K P L i hut hiu hx hy

      rw [supplyPrice]
      split
      · rename_i hn
        unfold q'
        rw [←add_assoc]
        exact X.public_assist N.optimal hi K P _ E R he hR (X.supply_out hj)
          (disjoint_left.mp hdis hn) (H K P L i hn hiu (fun hh => hx ⟨hn,hh⟩)
            (fun hh => hy ⟨hn,hh⟩))
      rename_i hn
      have hm : i ≠ j := fun he => hn (he.symm ▸ hj)
      split
      · rename_i hi'
        exact X.public_double N.optimal hi K P _ E R (he' ⟨i,hi'⟩) hR (X.supply_out hj) hi' hm
      rename_i hi'
      exact X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
        (X.public_empty E R hm hi'))
  have hc := X.supply_balance N.optimal hi R q' hR
  have ht : (∑ i ∈ X.claimPending, q' i) =
      (∑ i ∈ X.claimPending, q i) + X.publicCost E R := by
    simp [q',publicCharge,sum_add_distrib,hj]
  rw [ht] at hc
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza


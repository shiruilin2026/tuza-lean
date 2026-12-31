import Tuza.FlexPrices
import Tuza.BareTeam

/-! # A fifth comparison with no marginal price for regular requests -/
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

theorem bare_estimate_flex (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 2875/32 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 181/2 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke),
      ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.ClaimObstruction i →
      X.NetClaim K P X.paidSitesAll (X.reserveSelected L N') (fun _ _ _ _ _ _ => False) i (86 + q i) ∨
      X.FineSweep K P X.paidSitesAll (X.reserveSelected L N') (fun _ _ _ _ _ _ => False) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (-30) * (X.sites.card : ℝ) + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      5/4 * X.localProviders.card ≤
      392 * (packingNumber G : ℝ) + ∑ i ∈ X.claimPending, q i := by
  let M : Contract C := fun _ _ _ _ _ _ => False
  have hp := N.sweep_bare_network hb hm X hi hr (X.discountPrice q) (by
    intro K P L N'
    apply X.contracts_bare P K _ _ M (X.discountPrice q)
    intro i hut
    rw [discountPrice]
    by_cases hiu : i ∈ X.uSites
    · rw [ite_eq_left (X.u_pending hiu)]
      exact X.sweep_bare_sub K P M L N'
        (X.bare_u_site N.optimal hi K P M L N' hiu (fun _ _ _ _ _ h => h) (hu i hiu))
    apply X.bare_of_fine P K _ _ M
    have conv {z : ℝ} (hh : X.NetClaim K P X.paidSitesAll (X.reserveSelected L N') M i z) :
        X.FineSweep K P X.paidSitesAll (X.reserveSelected L N') M i z :=
      X.fine_of_sweep K P _ _ M (X.sweep_outside N.optimal K P _ _ M hiu
        (fun _ _ _ _ _ _ _ h => h) hh)
    split
    · rename_i ht
      by_cases hx : C.DuoExpensive (X.entry i)
      · exact conv (X.reserve_costly_net N.optimal hi K P L N' hut M hx
          (fun _ _ _ _ _ h => h) (hd i ht hiu hx))
      exact (H K P L N' i ht hiu hx (X.claim_obstruction N.optimal hi ht)).elim conv id
    apply conv
    split
    · exact X.discount_local N.optimal hi K P _ _ (by assumption) M (fun _ _ _ _ _ h => h)
    exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
      (X.direct_net K P _ _ M (X.claim_prices N.optimal hi P K L hut) (fun _ _ _ _ _ H => H)))
  linarith only [hp,X.discount_balance N.optimal hi q,
    Nat.cast_nonneg (α := ℝ) (X.givers \ X.outsiders X.paidSitesAll).card]

end NormalBlocks
end
end Tuza


import Tuza.HeadFund
import Tuza.MultipleReserveBound

/-! # The global payment for promises on heads -/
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

theorem head_estimate_total (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.HeadPaid K P X.paidSitesAll (X.reserveSelected L N') true i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + X.promiseCost := by
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)
  case neg =>
    exact (N.sweep_d_revision_estimate hb hm X hi hr q hu hd
      (fun _ _ _ i hj hn hx => False.elim (hh ⟨i,hj,hn,hx⟩))).trans
        (le_add_of_nonneg_right (by unfold promiseCost; positivity))
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hp := N.sweep_reserve_total hb hm X hi hr (X.revisedPrice (fun i => q i + X.promiseCharge j i))
    (X.promiseFund j) (fun _ _ _ _ _ _ _ H => H)
    (by
      intro i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [revisedPrice,ite_eq_left (X.u_pending hiu),promiseCharge,ite_eq_right hn,add_zero]
      exact ⟨fun _ _ _ _ _ H => hn H.1,hu i hiu⟩)
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [revisedPrice,ite_eq_left hut,promiseCharge,ite_eq_right hn,add_zero]
      exact ⟨fun _ _ _ _ _ H => hn H.1,hd i hut hiu hx⟩)
    (by
      intro K P L N' i hut hiu hx
      rw [revisedPrice]
      split
      · rename_i hi'
        rw [← add_assoc]
        exact X.promise_assist N.optimal hi K P _
          (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hj)))
          (H K P L N' i hi' hiu (fun hh => hx ⟨hi',hh⟩))
      rename_i hn
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
        (fun _ _ _ _ _ hm => hn (hm.1.symm ▸ hj))))
  have hc := X.revision_cost N.optimal hi (fun i => q i + X.promiseCharge j i)
  have ht : (∑ i ∈ X.claimPending, (q i + X.promiseCharge j i)) =
      (∑ i ∈ X.claimPending, q i) + X.promiseCost := by simp [promiseCharge,sum_add_distrib,hj]
  rw [ht] at hc
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza

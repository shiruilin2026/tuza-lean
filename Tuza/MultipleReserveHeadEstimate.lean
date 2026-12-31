import Tuza.MultipleReserveHeadBalance

/-! # Global cost with all repeated promises included in their own giver's price -/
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

theorem head_reduced_strong (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.HeadPaid K P X.paidSitesAll (X.reserveSelected L N') true i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
        3/2 * X.doubleGivers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 18 * X.givers.card := by
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)
  case neg =>
    have h0 := N.sweep_d_revision_estimate hb hm X hi hr q hu hd
      (fun _ _ _ i hj hn hx => False.elim (hh ⟨i,hj,hn,hx⟩))
    have hd' := (Nat.cast_le (α := ℝ)).mpr (card_le_card X.double_sub)
    linarith only [h0,hd',Nat.cast_nonneg (α := ℝ) X.doubleGivers.card]
  obtain ⟨j,hj,hju,hjd⟩ := hh
  have hdis := X.double_disjoint N.optimal hi X.doubleGivers (Subset.refl _)
  have hp := N.sweep_reserve_total hb hm X hi hr (X.headPrice (fun i => q i + X.singleCharge j i))
    (X.singleFund j) (fun _ _ _ _ _ _ _ H => H)
    (by
      intro i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [headPrice,ite_eq_left (X.u_pending hiu),singleCharge,ite_eq_right hn,add_zero]
      exact ⟨X.single_empty hn (disjoint_left.mp hdis (X.u_pending hiu)),hu i hiu⟩)
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [headPrice,ite_eq_left hut,singleCharge,ite_eq_right hn,add_zero]
      exact ⟨X.single_empty hn (disjoint_left.mp hdis hut),hd i hut hiu hx⟩)
    (by
      intro K P L N' i hut hiu hx
      rw [headPrice]
      split
      · rename_i hi'
        rw [← add_assoc]
        exact X.single_assist N.optimal hi K P _ (X.supply_out hj) (disjoint_left.mp hdis hi')
          (H K P L N' i hi' hiu (fun hh => hx ⟨hi',hh⟩))
      rename_i hn
      have hij : i ≠ j := fun he => hn (he.symm ▸ hj)
      split
      · exact X.single_double N.optimal hi K P _ (by assumption) hij
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
        (X.single_empty hij (by assumption))))
  have hc := X.head_balance N.optimal hi (fun i => q i + X.singleCharge j i)
  have ht : (∑ i ∈ X.claimPending, (q i + X.singleCharge j i)) =
      (∑ i ∈ X.claimPending, q i) + 18 * X.singlePromises.card := by
    simp [singleCharge,sum_add_distrib,hj]
  rw [ht] at hc
  have he : X.singlePromises.card + X.doubleGivers.card = X.givers.card := by
    rw [singlePromises,card_sdiff_of_subset X.double_sub,Nat.sub_add_cancel (card_le_card X.double_sub)]
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add] at he'
  linarith only [hp,hc,he']

theorem head_reduced_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.HeadPaid K P X.paidSitesAll (X.reserveSelected L N') true i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 18 * X.givers.card := by
  linarith only [N.head_reduced_strong hb hm X hi hr q hu hd H,
    Nat.cast_nonneg (α := ℝ) X.doubleGivers.card]

end NormalBlocks
end
end Tuza

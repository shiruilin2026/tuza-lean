import Tuza.UnsharedMaxProvider

/-! # The third cover credits 17 units for each local provider -/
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

variable {d p q l m a : Sym2 V}




variable (R : SiteSet F) (q : Fin (singleCount F) → ℝ)

def maxProviderPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else if i ∈ R then 69 else X.claimPrice i

include h hi

theorem max_provider_balance :
    X.balanceGap X.paidSitesAll (X.maxProviderPrice X.localProviders q) + 17 * X.localProviders.card ≤
      (∑ i ∈ X.claimPending, q i) + X.extraCredit := by
  have hA : (X.outsiders X.paidSitesAll) ⊆ X.otherSites := fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hB := X.supply_out.trans hA
  have hR : X.localProviders ⊆ X.outsiders X.paidSitesAll := inter_subset_right
  have hd := X.provider_disjoint h hi
  refine le_trans ?_ (add_le_add le_rfl (X.site_allowance h hi))
  unfold balanceGap
  rw [mul_comm,← nsmul_eq_mul,← sum_const,← inter_eq_right.mpr hA,
    ← inter_eq_right.mpr (hR.trans hA),← inter_eq_right.mpr hB,
    ← sum_ite_mem,← sum_ite_mem,← sum_ite_mem,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i ho

  by_cases hf : i ∈ X.outsiders X.paidSitesAll
  · by_cases hp : i ∈ X.claimPending
    · have hn := disjoint_left.mp hd hp
      simp only [maxProviderPrice,hf,hp,hn,↓reduceIte]
      split_ifs <;> linarith
    by_cases hx : i ∈ X.localProviders
    · simp only [maxProviderPrice,mem_inter,true_and,ho,hf,hp,hx,↓reduceIte]
      split_ifs <;> norm_num
    simp only [maxProviderPrice,mem_inter,true_and,ho,hf,hp,hx,↓reduceIte]
    have hh := (X.claim_price_le i).trans ((X.page_price_le i).trans (X.pending_upper i))
    by_cases hs : X.entry i ∈ C.specialSingles
    · simp only [hs,↓reduceIte]; split_ifs <;> linarith
    by_cases hl : i ∈ X.latentSites
    · simp only [hl,hs,↓reduceIte]; linarith
    simp only [hl,hs,↓reduceIte]
    linarith only [X.paid_exceptions hf hp hs hl]
  have hp : i ∉ X.claimPending := fun hh => hf (X.supply_out hh)
  have hn : i ∉ X.localProviders := fun he => hf (hR he)
  simp only [hf,hp,hn,↓reduceIte]
  split_ifs <;> norm_num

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

theorem provider_max_refund_estimate {E : Edges V} (he : E ⊆ C.blue)
    (he' : releasedEdges C ⊆ E)
    {j : Fin (singleCount (B ∪ O))} (hj : j ∈ X.claimPending)
    (hju : j ∉ X.uSites) (hjd : ¬C.DuoExpensive (X.entry j))
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, (if releasedEdges C ⊆ E then (329:ℝ)/4 else 371/4) ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → C.DuoExpensive (X.entry i) → 181/2 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers) (N' : ShortGrouping X.shortMembers L.red L.spoke),
      ∀ i ∈ X.claimPending, i ∉ X.uSites →
      ¬C.DuoExpensive (X.entry i) → X.Assisted K P X.paidSitesAll (X.reserveSelected L N') E i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      17 * X.localProviders.card + 15/2 * (X.givers \ X.outsiders X.paidSitesAll).card +
      14 * C.release.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 58 * E.card := by
  let R := X.localProviders
  have hdis := X.provider_disjoint N.optimal hi
  let q' i := q i + X.providerCharge E j i
  have hp := N.sweep_fine_refund_total hb hm X hi hr (X.maxProviderPrice R q')
    (X.giveContract E R j) (fun _ _ _ _ _ _ _ H => H)
    (by
      rintro w s b c T ⟨a,ha,ht⟩
      exact ⟨j,X.supply_out hj,.inl ⟨rfl,.inl ⟨a,he' ha,ht⟩⟩⟩)
    (by
      intro K P Z N' i hiu
      have hn : i ≠ j := fun he => hju (he ▸ hiu)
      rw [maxProviderPrice,ite_eq_left (X.u_pending hiu),show q' i = q i + X.providerCharge E j i from rfl, providerCharge,ite_eq_right hn,add_zero]
      exact X.sweep_u_given N.optimal hi K P Z N' hiu (X.supply_out hj)
        (X.public_empty E R hn (disjoint_left.mp hdis (X.u_pending hiu))) hn (hu i hiu))
    (by
      intro i hut hiu hx
      have hn : i ≠ j := fun he => hjd (he ▸ hx)
      rw [maxProviderPrice,ite_eq_left hut,show q' i = q i + X.providerCharge E j i from rfl, providerCharge,ite_eq_right hn,add_zero]
      exact ⟨X.public_empty E R hn (disjoint_left.mp hdis hut),hd i hut hiu hx⟩)
    (by
      intro K P L N' i hut hiu hx

      rw [maxProviderPrice]
      split
      · rename_i hn
        unfold q'
        rw [←add_assoc]
        exact X.provider_assist N.optimal hi K P _ E he (X.supply_out hj)
          (disjoint_left.mp hdis hn) (H K P L N' i hn hiu (fun hh => hx ⟨hn,hh⟩))
      rename_i hn
      have hm : i ≠ j := fun he => hn (he.symm ▸ hj)
      split
      · rename_i hi'
        exact X.max_provider_net K P _ E R he'
          (X.max_provider N.optimal hi K (mem_inter.mp hi').1) (X.supply_out hj) hm
      rename_i hi'
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
          (X.public_empty E R hm hi')))
  have hc := X.max_provider_balance N.optimal hi q'
  have ht : (∑ i ∈ X.claimPending, q' i) =
      (∑ i ∈ X.claimPending, q i) + X.providerCost E := by
    simp [q',providerCharge,sum_add_distrib,hj]
  rw [ht] at hc
  unfold providerCost at hc
  change _ ≤ _ + X.balanceGap _ (X.maxProviderPrice X.localProviders q') at hp
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza

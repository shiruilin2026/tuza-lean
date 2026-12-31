import Tuza.ProviderContract
import Tuza.SupplyBalance
/-! # Total cost with tail purchases included in the ordinary budget -/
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

def providerPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else if i ∈ R then 145/2 else X.claimPrice i

include h hi

theorem provider_disjoint : Disjoint X.claimPending X.localProviders :=
  (X.reserve_disjoint h hi).mono_right (inter_subset_left.trans X.givers_sub)

theorem provider_balance :
    X.balanceGap X.paidSitesAll (X.providerPrice X.localProviders q) + 27/2 * X.localProviders.card ≤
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
      simp only [providerPrice,hf,hp,hn,↓reduceIte]
      split_ifs <;> linarith
    by_cases hx : i ∈ X.localProviders
    · simp only [providerPrice,mem_inter,true_and,ho,hf,hp,hx,↓reduceIte]
      split_ifs <;> norm_num
    simp only [providerPrice,mem_inter,true_and,ho,hf,hp,hx,↓reduceIte]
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

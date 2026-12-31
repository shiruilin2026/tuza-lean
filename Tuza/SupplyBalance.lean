import Tuza.SupplyContract

/-! # Cost of combining ordinary claims and local payers -/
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

def supplyPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else if i ∈ R then 69 else X.claimPrice i

theorem paid_exceptions (ha : i ∈ X.outsiders X.paidSitesAll) (hn : i ∉ X.claimPending)
    (hs : X.entry i ∉ C.specialSingles) (hl : i ∉ X.latentSites) :
    X.claimPrice i ≤ 86 := by
  by_cases hp : i ∈ X.pagePending
  · exact X.claim_price_cap (Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hp,h⟩))
  refine (X.claim_price_le i).trans ?_
  by_cases hp' : i ∈ X.pending
  · exact X.page_price_cap (Classical.byContradiction fun h => hp (mem_filter.mpr ⟨hp',h⟩))
  exact (X.page_price_le i).trans (le_of_not_gt fun h' => hp' (mem_filter.mpr ⟨ha,hs,hl,h'⟩))

theorem supply_out : X.claimPending ⊆ X.outsiders X.paidSitesAll :=
  X.claim_pending_sub.trans (X.page_pending_sub.trans X.pending_smaller)

include h hi

theorem double_disjoint (hr : R ⊆ X.doubleGivers) :
    Disjoint X.claimPending R :=
  (X.reserve_disjoint h hi).mono_right (hr.trans (X.double_sub.trans X.givers_sub))

theorem supply_balance (hr : R ⊆ X.doubleGivers) :
    X.balanceGap X.paidSitesAll (X.supplyPrice R q) + 17 * R.card ≤
      (∑ i ∈ X.claimPending, q i) + X.extraCredit := by
  have hA : (X.outsiders X.paidSitesAll) ⊆ X.otherSites := fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hB := X.supply_out.trans hA
  have hR : R ⊆ X.outsiders X.paidSitesAll := fun _ hi' => X.double_out h hi (hr hi')
  have hd := X.double_disjoint h hi R hr
  refine le_trans ?_ (add_le_add le_rfl (X.site_allowance h hi))
  unfold balanceGap
  rw [mul_comm,← nsmul_eq_mul,← sum_const,← inter_eq_right.mpr hA,
    ← inter_eq_right.mpr (hR.trans hA),← inter_eq_right.mpr hB,
    ← sum_ite_mem,← sum_ite_mem,← sum_ite_mem,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i ho

  by_cases hf : i ∈ X.outsiders X.paidSitesAll
  · by_cases hp : i ∈ X.claimPending
    · have hn := disjoint_left.mp hd hp
      simp only [supplyPrice,hf,hp,hn,↓reduceIte]
      split_ifs <;> linarith
    by_cases hx : i ∈ R
    · simp only [supplyPrice,mem_inter,true_and,ho,hf,hp,hx,↓reduceIte]
      split_ifs <;> norm_num
    simp only [supplyPrice,mem_inter,true_and,ho,hf,hp,hx,↓reduceIte]
    have hh := (X.claim_price_le i).trans ((X.page_price_le i).trans (X.pending_upper i))
    by_cases hs : X.entry i ∈ C.specialSingles
    · simp only [hs,↓reduceIte]; split_ifs <;> linarith
    by_cases hl : i ∈ X.latentSites
    · simp only [hl,hs,↓reduceIte]; linarith
    simp only [hl,hs,↓reduceIte]
    linarith only [X.paid_exceptions hf hp hs hl]
  have hp : i ∉ X.claimPending := fun hh => hf (X.supply_out hh)
  have hn : i ∉ R := fun he => hf (hR he)
  simp only [hf,hp,hn,↓reduceIte]
  split_ifs <;> norm_num

end
end Tuza.ColorPlan.RegularIndex

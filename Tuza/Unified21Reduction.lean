import Tuza.Unified21Install
import Tuza.ReceiptReduction

/-! # Retaining all valid local reductions outside a funded batch -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) [Nonempty V] {E : Finset (Edges V)}

theorem prior_included21 : X.lateClients ⊆ X.fullMixed21 :=
  (union_subset_union (show X.gGroup21 ⊆ X.soloGroup21 from subset_union_left)
    (Subset.refl X.repeated21)).trans subset_union_left

def reducedAfter21 (E : Finset (Edges V)) := ∑ i ∈ X.openClaims E, X.reducedDebit i
def unitsAfter21 (E : Finset (Edges V)) := ∑ i ∈ X.openClaims E, X.fallbackUnits i

omit [Nonempty V] in
theorem units_bound21 (E : Finset (Edges V)) :
    4 * X.reducedAfter21 E ≤ X.unitsAfter21 E ∧
    X.unitsAfter21 E ≤ 120 * (X.openClaims E).card := by
  constructor
  · rw [reducedAfter21,unitsAfter21,mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => by
      linarith only [show X.reducedDebit i ≤ (X.fallbackUnits i : ℝ)/4 from min_le_right _ _]
  simpa [unitsAfter21,mul_comm] using sum_le_sum (s := X.openClaims E)
    (f := X.fallbackUnits) (g := fun _ => 120) (fun i _ => X.fallback_cap i)

variable (he : X.lateClients ⊆ E)
include he

theorem after_outstanding21 : X.openClaims E ⊆ X.outstanding := by
  intro i hi
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨hp,fun hx => hn ?_⟩
  rcases mem_union.mp hx with h'|h'
  · exact mem_union_left _ h'
  obtain ⟨hr,hg⟩ := mem_filter.mp h'
  exact mem_union_right _ (mem_filter.mpr ⟨hr,he hg⟩)

theorem smaller_units21 : X.unitsAfter21 E ≤ X.residualUnits :=
  sum_le_sum_of_subset (X.after_outstanding21 he)

theorem reduced_balance21 :
    X.balanceGap (X.totalAfter21 E) X.reducedCharge + X.openClaimsGap E =
    X.balanceGap (X.totalAfter21 E) X.jointPrice + X.reducedAfter21 E := by
  have hs : X.openClaims E ⊆ X.outsiders (X.totalAfter21 E) := by
    rw [X.otherAfter21]
    intro i hu
    have hm := X.outstanding_out (X.after_outstanding21 he hu)
    rw [X.otherAfter21] at hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp (X.openClaims_after E hu)).2⟩
  have h₁ : ∀ i ∈ X.outsiders (X.totalAfter21 E) \ X.openClaims E,
      X.reducedCharge i - 86 = X.jointPrice i - 86 := by
    intro i hi
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hi
    rw [X.otherAfter21] at ho
    have hm : i ∉ X.outstanding := by
      intro hh
      obtain ⟨hu,hc⟩ := mem_sdiff.mp hh
      refine hn (mem_sdiff.mpr ⟨hu,fun h => ?_⟩)
      rcases mem_union.mp h with h|h
      · exact hc (mem_union_left _ h)
      exact (mem_filter.mp ho).2 (mem_filter.mp h).2
    rw [reducedCharge,ite_eq_right hm]
  have h₂ : ∀ i ∈ X.openClaims E, X.reducedCharge i - 86 = X.reducedDebit i :=
    fun i hi => by simp [reducedCharge,X.after_outstanding21 he hi]
  have h₃ : ∀ i ∈ X.openClaims E, X.jointPrice i - 86 = X.poolPrice X.paidSitesAll i - 86 :=
    fun i hi => by rw [X.outstanding_price (X.after_outstanding21 he hi)]
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.reducedCharge i - 86) hs,
    ← sum_sdiff (f := fun i => X.jointPrice i - 86) hs,
    sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃]
  unfold reducedAfter21 openClaimsGap
  ring

variable {X} {I J : Type*} [Fintype I] [Fintype J] {δ : ℝ}

include h hi in
theorem Registered21.reduced_solution (A : X.Registered21 E δ I J)
    (hd : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card ≤
       86 * (singleCount F : ℝ) + (X.reducedAfter21 E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L',U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected E hd]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.reducedCharge)
    (fun i hu => X.claim_expand h P K L (X.reduced_prices h hi K P L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.reducedCharge) (X.wideSub19 E hd)
    (fun R' HF => X.unified_mixed_full h hi P K R' Y L' hy E hd ha hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 E hd,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.reduced_balance21 he,X.wide_shortfall19 h hi E hd]

end
end Tuza.ColorPlan.RegularIndex

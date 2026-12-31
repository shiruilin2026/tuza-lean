import Tuza.LatentSelection

/-! # Accounting for free latent omissions in the regular comparison

The first inequality allows arbitrary incoming requests and an arbitrary
joint rule on nonregular singles. It keeps all savings on special bases.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) {p : ℝ}

def extraCredit : ℝ := 14 * X.freeSites.card + 6 * X.closed.card +
    36 * ((C.specialSingles.card : ℝ) - X.closed.card) + 44 * X.latentSites.card

include h hi
theorem latent_budget (P : X.Plans) (Q : X.Orders) {Y : X.Extra} (D : X.Remainder K Q Y) :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) +
         (X.outside P Y + ∑ s, X.avgIn P Q s - 116 * X.simple.card - 86 * X.remaining.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi D
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K Q h hi D w π σ,R,?_⟩
  have hp := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  linarith only [h₁,h₂,h₃,hp,hR,hw]

theorem latent_pay (H : X.CanPay X.remaining p) :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (p - 86 * X.remaining.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  have eq : X.simple ∪ X.remaining = X.outsideSites := by
    ext i
    have hu : i ∈ X.sites → i ∈ X.strong := fun hh => X.regular_strong hh
    simp only [simple,remaining,outsideSites,mem_union,mem_sdiff,mem_univ,true_and]
    tauto
  have hA := (X.canPay_simple h hi).union H
  rw [eq] at hA
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨Y,D,hY⟩ := X.build_remainder h hi K hA P
  obtain ⟨A,R,hw⟩ := X.latent_budget h hi K P X.noRequests D
  simp only [X.no_incoming,sum_const_zero,add_zero] at hw
  exact ⟨A,R,by linarith only [hw,hY]⟩

theorem site_allowance :
    ∑ i ∈ X.otherSites, (if X.entry i ∈ C.specialSingles then (36 : ℝ) else 0) +
    ∑ i ∈ X.otherSites, (if i ∈ X.latentSites then (44 : ℝ) else 0) ≤ X.extraCredit := by
  let W := X.otherSites.filter fun i => X.entry i ∈ C.specialSingles
  have hd : Disjoint X.closed W := by
    intro U hu hv i hi'
    have h₁ := (mem_sdiff.mp (mem_filter.mp (hu hi')).1).1
    have h₂ := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp (hv hi')).1).1).2
    exact False.elim (h₂ h₁)
  have hle : X.closed.card + W.card ≤ C.specialSingles.card := by
    rw [← card_union_of_disjoint hd,← card_image_of_injective _ X.entry.injective]
    refine card_le_card ?_
    intro S hS
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hS
    rcases mem_union.mp hi' with hm|hm
    · exact C.closedStrong_subset (mem_filter.mp hm).2
    exact (mem_filter.mp hm).2
  have heq : X.otherSites.filter (fun i => i ∈ X.latentSites) = X.latentSites := by
    ext i
    simp only [latentSites,mem_filter,and_self_left]
  rw [← sum_filter,← sum_filter,heq]
  change (∑ _ ∈ W, (36 : ℝ)) + _ ≤ _
  simp only [sum_const,nsmul_eq_mul,extraCredit]
  have hn := (Nat.cast_le (α := ℝ)).mpr hle
  rw [Nat.cast_add] at hn
  linarith only [hn,Nat.cast_nonneg (α := ℝ) X.freeSites.card,
    Nat.cast_nonneg (α := ℝ) X.closed.card]

end
end Tuza.ColorPlan.RegularIndex

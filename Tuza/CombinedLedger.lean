import Tuza.CombineOrders

/-! # Combining the local charges with the regular comparison (§17.2)
Auxiliary random choices, including the page choices, can all be
fixed at once. Protection holds pointwise, before averaging. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace RegularIndex
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Nonempty Ω]
    (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
    (Q : Ω → ι → X.Orders) (Y : Ω → ι → X.Extra)
    (grant : Ω → X.Grants)
    (H : ∀ ω, X.Coordinated K (X.combineOrders (Q ω)) (X.combineSets (Y ω)) (grant ω))

include h hinj H in
theorem combined_ledger (B : ι → ℝ)
    (hb : ∀ i, (𝔼 ω, (X.outside P (Y ω i) + X.totalOrders P (Q ω i))) ≤ B i) :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) +
         ((∑ i, B i) - 116 * X.simple.card - 86 * X.remaining.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  have hh := sum_le_sum (s := univ) fun i _ => hb i
  rw [← expect_sum_comm (f := fun ω i => X.outside P (Y ω i) + X.totalOrders P (Q ω i))] at hh
  obtain ⟨ω,_,hω⟩ := exists_le_of_expect_le univ_nonempty hh
  have hc := (X.combined_charge P (Q ω) (Y ω)).trans hω
  obtain ⟨A,R,ha⟩ := X.latent_budget h hinj K P _ ((H ω).remainder h hinj)
  unfold totalOrders at hc
  exact ⟨A,R,by linarith only [ha,hc]⟩

include h hinj H in
/-- Outgoing requests are charged to the sender. Their credits are
subtracted from the local budget of the receiver. -/
theorem transferred_ledger (B : ι → ℝ) (transfer : ι → ι → ℝ)
    (hb : ∀ i, (𝔼 ω, (X.outside P (Y ω i) + X.totalOrders P (Q ω i))) +
      (∑ j, transfer i j) ≤ B i + ∑ j, transfer j i) :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) +
         ((∑ i, B i) - 116 * X.simple.card - 86 * X.remaining.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  let B' := fun i => B i + (∑ j, transfer j i) - (∑ j, transfer i j)
  have hb' : (∑ i, B' i) = ∑ i, B i := by
    unfold B'
    rw [sum_sub_distrib,sum_add_distrib,sum_comm (f := fun i j => transfer j i),add_sub_cancel_right]
  rw [← hb']
  exact X.combined_ledger h hinj K P Q Y grant H B' (fun i => le_sub_iff_add_le.mpr (hb i))

end RegularIndex
end
end Tuza.ColorPlan

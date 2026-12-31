import Tuza.Itemized
import Tuza.ChargeLocal

/-! # Combining the itemized charges and transfers (§§17.2, 22–23) -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) (P : X.Plans) (Q : X.Orders) {Y : X.Extra}
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Nonempty Ω]

def sumAmounts (a : ι → X.Amount) : X.Amount :=
  fun w π σ b c => ∑ i, a i w π σ b c

theorem amount_total (a : ι → X.Amount) :
    X.totalCharge P (X.sumAmounts a) = ∑ i, X.totalCharge P (a i) := by
  unfold totalCharge sumAmounts
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro w _
  rw [← mul_sum]
  simp only [← expect_sum_comm]
  congr 1
  apply expect_congr rfl
  intro π _
  apply expect_congr rfl
  intro σ _
  rw [sum_add_distrib,← mul_sum,← mul_sum,← expect_sum_comm,← expect_sum_comm]

theorem combine_accounts (Y : ι → X.Extra) (a : ι → X.Amount) (H : ∀ i, X.Accounts (Y i) (a i)) :
    X.Accounts (X.combineSets Y) (X.sumAmounts a) := by
  intro w π σ b c
  exact le_trans (by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le)
    (sum_le_sum (s := univ) (f := fun i => ((Y i w π σ b c).card : ℝ))
      (fun i _ => H i w π σ b c))

theorem combine_local (a : ι → X.Amount) {d : ℕ} {B : ι → ℝ}
    (H : ∀ i, X.LocalAmount (a i) d (B i)) :
    X.LocalAmount (X.sumAmounts a) d (∑ i, B i) := by
  intro w π σ
  have aux (S : Finset ι) : Cut.IntegerBill d (∑ i ∈ S, B i)
      (fun x => ∑ i ∈ S, a i w π σ true (Cut.color x)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Cut.IntegerBill.zero (Fintype.card V) d
    | @insert i S hi ih =>
      simpa only [sum_insert hi,max_self] using (H i w π σ).add ih
  exact aux univ

structure Allocation (K : C.BlockKit) (P : X.Plans) (Ω ι : Type*) [Fintype ι] [Fintype Ω] where
  purchases : Ω → ι → X.Extra
  charges : Ω → ι → X.Amount
  orders : Ω → ι → X.Orders
  counted : ∀ ω i, X.Accounts (purchases ω i) (charges ω i)
  covered : ∀ ω, X.Remainder K (X.combineOrders (orders ω)) (X.combineSets (purchases ω))
  reds : ∀ ω, X.ExtraBuys (X.combineSets (purchases ω))
  budget : ι → ℝ
  transfer : ι → ι → ℝ
  bound : ∑ i, budget i ≤ X.allowance
  localBound : ∀ i, (𝔼 ω, (X.totalCharge P (charges ω i) + X.totalOrders P (orders ω i))) +
      (∑ j, transfer i j) ≤ budget i + ∑ j, transfer j i

namespace Allocation
variable {X K P} (A : X.Allocation K P Ω ι)
include A

omit [Nonempty Ω] in
theorem combined_cost :
    (𝔼 ω, (X.totalCharge P (X.sumAmounts (A.charges ω)) +
      X.totalOrders P (X.combineOrders (A.orders ω)))) ≤ X.allowance := by
  have ht := sum_le_sum (s := univ) fun i _ => A.localBound i
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f := fun i j => A.transfer j i)] at ht
  have hh := (add_le_add_iff_right _).mp ht
  rw [← expect_sum_comm] at hh
  refine le_trans (expect_le_expect ?_) (hh.trans A.bound)
  intro ω _
  rw [X.amount_total,sum_add_distrib]
  exact add_le_add le_rfl (X.combineOrders_price P (A.orders ω))

include h hi
theorem realize : Nonempty (X.Balanced K P) := by
  obtain ⟨ω,_,hw⟩ := exists_le_of_expect_le univ_nonempty A.combined_cost
  obtain ⟨_,_,_,L,_⟩ := X.settle_items h hi K P _
    (X.combine_accounts _ _ (A.counted ω)) (A.covered ω) (A.reds ω) hw
  exact ⟨L⟩

theorem realize_local {d : ℕ} {B : ι → ℝ}
    (H : ∀ ω i, X.LocalAmount (A.charges ω i) d (B i)) :
    ∃ L : X.Balanced K P, Cut.IntegerBill (max 17 d) (2 * packingNumber G + ∑ i, B i)
      (fun x => L.rule.count true (Cut.color x)) := by
  obtain ⟨ω,_,hw⟩ := exists_le_of_expect_le univ_nonempty A.combined_cost
  have ha := X.combine_accounts _ _ (A.counted ω)
  obtain ⟨w,π,σ,L,heq⟩ := X.settle_items h hi K P _ ha (A.covered ω) (A.reds ω) hw
  refine ⟨L,?_⟩
  rw [heq]
  exact X.itemized_local h hi K _ ha (A.covered ω) (X.combine_local _ (H ω)) w π σ

end Allocation
end
end Tuza.ColorPlan.RegularIndex

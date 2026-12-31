import Tuza.RemainingEstimate
import Tuza.CombinedLedger

/-! # Accounting after the fan reconfigurations (§§17.2, 22)

A ledger here records net allowances after all transfers and order fees
have been settled. Its saving at each site comes from the regular plan or
from an actual free or latent omission.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) (P : X.Plans) (Q : X.Orders) {Y : X.Extra}

def creditAt (i : Fin (singleCount F)) : ℝ :=
  (∑ s : X.sites, if s.val = i then 1 - P.p s else 0) +
  (if i ∈ X.freeSites then 1 else 0) + (if i ∈ X.latentSites then 1 else 0)

def netLedger : Ledger (singleCount F) C.release.card where
  cost i := 86 + 44 * X.creditAt P i - (if i ∈ X.sites then 1/4 else 0)
  joint _ := 14
  saving := X.creditAt P
  regular := X.sites
  transfer _ _ := 0
  charge _ _ := 0
  perSingle i := by simp
  perBase r := by simp

theorem net_saving :
    ∑ i, (X.netLedger P).saving i =
      (∑ s, (1 - P.p s)) + X.freeSites.card + X.latentSites.card := by
  simp only [netLedger,creditAt,sum_add_distrib]
  rw [sum_comm]
  simp

theorem net_total :
    (∑ i, (X.netLedger P).cost i) + (∑ r, (X.netLedger P).joint r) =
      86 * (singleCount F : ℝ) + 14 * C.release.card +
       44 * ((∑ s, (1 - P.p s)) + X.freeSites.card + X.latentSites.card) -
       (X.sites.card : ℝ)/4 := by
  rw [← X.net_saving P]
  simp only [netLedger,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,filter_mem_eq_inter,univ_inter]
  ring

def allowance : ℝ := 116 * X.simple.card + 86 * X.remaining.card +
  14 * C.release.card + X.extraCredit + 36 * X.moveSites.card

structure Balanced (K : C.BlockKit) (P : X.Plans) where
  rule : C.Corrections K
  buys : rule.Buys X.moveReds
  repair : Repairs G F
  saving : (∑ i, (X.netLedger P).saving i) ≤ (repair.omitEdges.card : ℝ) - repair.buy.card
  balance : rule.weight - 36 * C.specialSingles.card - 36 * X.moveSites.card ≤
    (∑ i, (X.netLedger P).cost i) + ∑ r, (X.netLedger P).joint r

def ExtraBuys (Y : X.Extra) := ∀ w π σ c, ∀ r ∈ X.moveReds,
  Cut.same c r = true → r ∈ Y w π σ true c

include h hi in
theorem fund_moves (D : X.Remainder K Q Y) (H : X.ExtraBuys Y)
    (budget : X.outside P Y + X.totalOrders P Q ≤ X.allowance) :
    ∃ w π σ, ∃ L : X.Balanced K P, L.rule = X.combined K Q h hi D w π σ := by
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi D
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨w,π,σ,⟨X.combined K Q h hi D w π σ,fun c r hr hc => mem_union_right _ (H w π σ c r hr hc),
    R,by rw [X.net_saving]; exact hR,?_⟩,rfl⟩
  have hp := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  rw [X.net_total P]
  unfold allowance totalOrders extraCredit at budget
  linarith only [h₁,h₂,h₃,hp,hw,budget]

end
end Tuza.ColorPlan.RegularIndex

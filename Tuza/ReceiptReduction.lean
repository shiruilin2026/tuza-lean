import Tuza.ReceiptFallback

/-! # Retaining the cheaper valid price at every remaining single -/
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


variable [Nonempty V]

def reducedDebit (i : Fin (singleCount F)) :=
  min (X.poolPrice X.paidSitesAll i - 86) ((X.fallbackUnits i : ℝ)/4)

def reducedCharge (i : Fin (singleCount F)) :=
  if i ∈ X.outstanding then 86 + X.reducedDebit i else X.jointPrice i

def reducedGap := ∑ i ∈ X.outstanding, X.reducedDebit i
def residualUnits := ∑ i ∈ X.outstanding, X.fallbackUnits i

theorem outstanding_out : X.outstanding ⊆ X.outsiders (X.totalAfter21 X.lateClients) := by
  rw [X.late_unselected _ X.late_clients_sub]
  exact fun i hu => mem_sdiff.mpr ⟨X.pending_smaller (X.page_pending_sub
    (X.local_claim_pending_sub (X.outstanding_local hu))),(mem_sdiff.mp hu).2⟩

theorem outstanding_price (hu : i ∈ X.outstanding) :
    X.jointPrice i = X.poolPrice X.paidSitesAll i := by
  have ha := X.outstanding_local hu
  obtain ⟨hp,hn⟩ := mem_filter.mp ha
  have hd : i ∉ X.discountSites := fun hc => (mem_sdiff.mp hc).2 (X.claim_costly_sub ha)
  rw [jointPrice,ite_eq_right hd,sub_zero,localClaimPrice,ite_eq_right hn,
    pagePrice,ite_eq_right (mem_filter.mp hp).2]

theorem reduced_caps :
    0 ≤ X.reducedGap ∧ X.reducedGap ≤ X.outstandingGap ∧
    4 * X.reducedGap ≤ X.residualUnits ∧ X.residualUnits ≤ 120 * X.outstanding.card := by
  refine ⟨sum_nonneg ?_,sum_le_sum (fun _ _ => min_le_left _ _),?_,?_⟩
  · intro i hu
    have hm := X.page_pending_sub (X.local_claim_pending_sub (X.outstanding_local hu))
    exact le_min (sub_nonneg.mpr (mem_filter.mp hm).2.2.2.le) (by positivity)
  · rw [reducedGap,residualUnits,mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => by
      linarith only [show X.reducedDebit i ≤ (X.fallbackUnits i : ℝ)/4 from min_le_right _ _]
  simpa [residualUnits,mul_comm] using sum_le_sum (s := X.outstanding)
    (f := X.fallbackUnits) (g := fun _ => 120) (fun i _ => X.fallback_cap i)

theorem reduced_balance :
    X.balanceGap (X.totalAfter21 X.lateClients) X.reducedCharge + X.outstandingGap =
    X.balanceGap (X.totalAfter21 X.lateClients) X.jointPrice + X.reducedGap := by
  have hs := X.outstanding_out
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.reducedCharge i - 86) hs,
    ← sum_sdiff (f := fun i => X.jointPrice i - 86) hs]
  have h₁ : ∀ i ∈ X.outsiders (X.totalAfter21 X.lateClients) \ X.outstanding,
      X.reducedCharge i - 86 = X.jointPrice i - 86 := by
    intro i hi
    simp [reducedCharge,(mem_sdiff.mp hi).2]
  have h₂ : ∀ i ∈ X.outstanding,
      X.reducedCharge i - 86 = X.reducedDebit i := fun i hi => by simp [reducedCharge,hi]
  have h₃ : ∀ i ∈ X.outstanding, X.jointPrice i - 86 = X.poolPrice X.paidSitesAll i - 86 :=
    fun i hi => by rw [X.outstanding_price hi]
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃]
  change (_ + X.reducedGap) + X.outstandingGap = (_ + X.outstandingGap) + X.reducedGap
  ring

include h hi

theorem reduced_prices (Z : C.KLabels X.shortMembers)
    (ho : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (X.reducedCharge i) := by
  have hb := X.joint_prices h hi P K Z ho
  unfold reducedCharge
  split
  · rename_i hu
    rw [X.outstanding_price hu] at hb
    unfold reducedDebit
    rcases le_total (X.poolPrice X.paidSitesAll i - 86) ((X.fallbackUnits i : ℝ)/4) with hl|hl
    · rw [min_eq_left hl,add_sub_cancel]
      exact hb
    rw [min_eq_right hl]
    exact X.local_fallback h hi K P Z hu
  exact hb

end
end Tuza.ColorPlan.RegularIndex


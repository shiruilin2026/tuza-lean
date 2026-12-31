import Tuza.Extend21Localize

/-! # Repricing the remaining singles by the actual contacts -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (Z : C.KLabels X.shortMembers)
    (E : Finset (Edges V))

def narrowUnits21 (i : Fin (singleCount F)) : ℕ :=
  if C.cutWidth21 (X.entry i) ≤ 18 ∧ i ∉ X.openPairs
  then min (X.smallFee i) (X.fallbackUnits i) else X.fallbackUnits i

def narrowDebit21 (i : Fin (singleCount F)) : ℝ :=
  min (X.poolPrice X.paidSitesAll i - 86) ((X.narrowUnits21 i : ℝ)/4)

def narrowAfter21 := ∑ i ∈ X.openClaims E, X.narrowDebit21 i
def narrowCount21 := ∑ i ∈ X.openClaims E, X.narrowUnits21 i

theorem narrow_le21 (i) : X.narrowUnits21 i ≤ X.fallbackUnits i := by
  unfold narrowUnits21
  split
  · exact min_le_right _ _
  exact le_rfl

theorem narrow_bounds21 : 4 * X.narrowAfter21 E ≤ X.narrowCount21 E ∧
    X.narrowCount21 E ≤ X.unitsAfter21 E ∧ X.narrowAfter21 E ≤ X.reducedAfter21 E := by
  refine ⟨?_,sum_le_sum fun i _ => X.narrow_le21 i, sum_le_sum fun i _ =>
    min_le_min le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr (X.narrow_le21 i)) (by norm_num))⟩
  rw [narrowAfter21,narrowCount21,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun i _ => by
    linarith only [show X.narrowDebit21 i ≤ (X.narrowUnits21 i : ℝ)/4 from min_le_right _ _]

theorem narrow_cap21 (hs : C.cutWidth21 (X.entry i) ≤ 18) :
    X.narrowUnits21 i ≤ 62 := by
  by_cases ho : i ∈ X.openPairs
  · apply (X.narrow_le21 i).trans
    unfold fallbackUnits
    simp [ho,X.fallback_open ho]
  rw [narrowUnits21,ite_eq_left ⟨hs,ho⟩]
  exact (min_le_left _ _).trans ((X.fee_le i).trans (by decide))

theorem nine_cap21 (hs : (C.activeContacts21 (X.entry i)).card ≤ 9) :
    X.narrowUnits21 i ≤ 62 := X.narrow_cap21 (width_le_twice21.trans (by omega))

theorem narrow_failure21 (hx : 62 < X.narrowUnits21 i) :
    18 < C.cutWidth21 (X.entry i) ∧ 9 < (C.activeContacts21 (X.entry i)).card ∧
    21 < (contactVertices G (X.entry i)).card ∧ ¬X.ShortPaymentPair i := by
  refine ⟨lt_of_not_ge fun hs => hx.not_ge (X.narrow_cap21 hs),
    lt_of_not_ge fun hs => hx.not_ge (X.nine_cap21 hs),
    lt_of_not_ge fun hs => hx.not_ge ((X.narrow_le21 i).trans (X.fallback_small hs)),?_⟩
  intro hp
  apply hx.not_ge
  apply (X.narrow_le21 i).trans
  unfold fallbackUnits
  split
  · exact (X.fee_le i).trans (by norm_num)
  simp

variable [Nonempty V]

def narrowCharge21 (i : Fin (singleCount F)) : ℝ :=
  if i ∈ X.openClaims E then 86 + X.narrowDebit21 i else X.fifthCharge21 E i

include h hi

theorem narrow_fee21 (hu : i ∈ X.outstanding) (hs : C.cutWidth21 (X.entry i) ≤ 18)
    (ho : i ∉ X.openPairs) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (86 + (X.smallFee i : ℝ)/4) := by
  have hc := X.pending_width21 h (X.outstanding_local hu) hs
  refine X.localize21 h P K _ _ ?_ hs
  unfold smallFee
  split
  · rename_i hn
    exact X.duo_claim_mono K P _ _ (X.reserve_price h hi K P _ _ hc hn) (by norm_num)
  split
  · rename_i hg
    exact X.duo_claim_mono K P _ _ (X.giant_uniform h hi K P _ _ hg) (by norm_num)
  apply X.duo_claim_mono K P _ _ (X.user_direct h hi K P Z (mem_sdiff.mpr ⟨hc,ho⟩))
  unfold ordinaryDebit
  split_ifs <;> norm_num

theorem narrow_payment21 (hu : i ∈ X.outstanding) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (86 + (X.narrowUnits21 i : ℝ)/4) := by
  have H := X.local_fallback h hi K P Z hu
  unfold narrowUnits21
  split
  · rename_i he
    rcases le_total (X.smallFee i) (X.fallbackUnits i) with hf|hf
    · rw [min_eq_left hf]
      exact X.narrow_fee21 h hi K P Z hu he.1 he.2
    rw [min_eq_right hf]
    exact H
  exact H

variable (he : X.lateClients ⊆ E)
include he

theorem narrow_prices21 (ho : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (X.narrowCharge21 E i) := by
  unfold narrowCharge21
  split
  · rename_i hx
    have hu := X.after_outstanding21 he hx
    have hb := X.joint_prices h hi P K Z ho
    rw [X.outstanding_price hu] at hb
    unfold narrowDebit21
    rcases le_total (X.poolPrice X.paidSitesAll i - 86) ((X.narrowUnits21 i : ℝ)/4) with hl|hl
    · rw [min_eq_left hl,add_sub_cancel]
      exact hb
    rw [min_eq_right hl]
    exact X.narrow_payment21 h hi K P Z hu
  exact X.fifth_prices21 h hi E K P Z ho

theorem narrow_balance21 :
    X.balanceGap (X.totalAfter21 E) (X.narrowCharge21 E) + X.reducedAfter21 E =
    X.balanceGap (X.totalAfter21 E) (X.fifthCharge21 E) + X.narrowAfter21 E := by
  have hs : X.openClaims E ⊆ X.outsiders (X.totalAfter21 E) := by
    rw [X.otherAfter21]
    intro i hu
    have hm := X.outstanding_out (X.after_outstanding21 he hu)
    rw [X.otherAfter21] at hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp (X.openClaims_after E hu)).2⟩
  have h₁ : ∀ i ∈ X.outsiders (X.totalAfter21 E) \ X.openClaims E,
      X.narrowCharge21 E i - 86 = X.fifthCharge21 E i - 86 := by
    intro i hi
    rw [narrowCharge21,ite_eq_right (mem_sdiff.mp hi).2]
  have h₂ : ∀ i ∈ X.openClaims E, X.narrowCharge21 E i - 86 = X.narrowDebit21 i :=
    fun i hi => by simp [narrowCharge21,hi]
  have h₃ : ∀ i ∈ X.openClaims E, X.fifthCharge21 E i - 86 = X.reducedDebit i := by
    intro i hu
    have hn : i ∉ X.fifthSites21 E := by
      intro hh
      obtain ⟨_,e,f,g,r,t,A,J,hb⟩ := mem_filter.mp hh
      exact hb.ne_empty (X.no_fifth21 h hi (mem_sdiff.mp hu).1 A J)
    simp [fifthCharge21,hn,reducedCharge,X.after_outstanding21 he hu]
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.narrowCharge21 E i - 86) hs,
    ← sum_sdiff (f := fun i => X.fifthCharge21 E i - 86) hs,
    sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃]
  unfold narrowAfter21 reducedAfter21
  ring

end
end Tuza.ColorPlan.RegularIndex

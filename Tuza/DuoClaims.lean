import Tuza.DuoRates
import Tuza.DuoRestricted

/-! # From all two-list cases to ticket claims (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
variable (X : C.RegularIndex) (L : C.KLabels X.shortMembers)

variable (K : C.BlockKit) (P : X.Plans)

def DuoUnpaid (i : Fin (singleCount F)) : Prop :=
  ∃ T o, C.DuoDuty (X.entry i) T o ∧ X.DuoFee i T o ∧
    ¬ X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T o.price

include h hi

theorem duo_outcome_claim (H : K.DuoOutcome (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 86 ∨
      (C.OuterDesignations (X.entry i) ∧ ¬ X.ScarceOpposite i) ∨ X.DuoUnpaid L K P i := by
  let D := X.paidSitesAll
  let M := X.selectedRule L
  have pay {T o} (A : C.DuoDuty (X.entry i) T o) :
      X.HeadBill K P D M i T o.price ∨ X.DuoUnpaid L K P i := by
    by_cases hf : X.DuoFee i T o
    · exact or_iff_not_imp_left.mpr fun hn => ⟨T,o,A,hf,hn⟩
    exact .inl (X.duo_fee_bill h hi L K P A hf)
  cases H with
  | stop H =>
    refine .inl (X.claim_mark K P D M (X.finish_duo K P D M H ?_))
    simpa only [Rat.cast_zero] using X.empty_bill K P D M i
  | one A H =>
    rcases pay A with B|B
    · exact .inl (X.claim_mark K P D M (X.finish_duo K P D M H B))
    exact .inr (.inr B)
  | two A B H =>
    rcases pay A with R|R
    case inr => exact .inr (.inr R)
    rcases pay B with U|U
    case inr => exact .inr (.inr U)
    refine .inl (X.claim_mark K P D M (X.finish_duo K P D M H ?_))
    rw [Rat.cast_mul, Rat.cast_ofNat, two_mul]
    exact X.join_bill K P D M R U
  | pattern H =>
    by_cases hr : X.ScarceOpposite i
    · obtain ⟨T,R,A,hT,hR⟩ := H
      exact .inl (X.outer_mark h K P D M (X.outer_P h hi P D M A hT hR) hr)
    exact .inr (.inl ⟨.inl H,hr⟩)
  | prime H =>
    obtain ⟨T,A,R⟩ := H.light h hi K
    rcases pay A with B|B
    · exact .inl (X.claim_mark K P D M (X.finish_duo K P D M R B))
    exact .inr (.inr B)

theorem duo_claims (hu : i ∈ X.pagePending)
    (A : C.ShortDuo (X.entry i) e f g r s) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 86 ∨
      (C.OuterDesignations (X.entry i) ∧ ¬ X.ScarceOpposite i) ∨ X.DuoUnpaid L K P i :=
  X.duo_outcome_claim h hi L K P
    (A.outcome h hi K (X.pending_facts (X.page_pending_sub hu)).2.2.1)

theorem duo_claim (hu : i ∈ X.pagePending) (A : C.ShortDuo (X.entry i) e f g r s)
    (hr : X.ScarceOpposite i)
    (H : ∀ T o, C.DuoDuty (X.entry i) T o → X.DuoFee i T o →
      X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T o.price) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 86 := by
  rcases X.duo_claims h hi L K P hu A with B|⟨_,B⟩|⟨T,o,B,hF,hN⟩
  · exact B
  · exact False.elim (B hr)
  exact False.elim (hN (H T o B hF))

end RegularIndex
end
end Tuza.ColorPlan

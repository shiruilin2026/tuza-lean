import Tuza.DuoOpposite

/-! # A graph criterion for simultaneous payment of the two short requests -/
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

open scoped Classical
variable (K : C.BlockKit) (P : X.Plans)

def DuoBarrier (i : Fin (singleCount F)) : Prop :=
  ¬ C.DuoPrime (X.entry i) ∧
  ∃ T o, C.DuoDuty (X.entry i) T o ∧ X.DuoOpponent i T o ∧
    o.price < X.duoCharge i T ∧
    ((∃ K : C.BlockKit, K.DuoPlan (X.entry i) (halfRequest T) o.price) ∨
      ∃ R, C.DuoDuty (X.entry i) R o ∧ 2 * o.price < X.duoCharge i T + X.duoCharge i R ∧
        (∃ K : C.BlockKit, K.DuoPlan (X.entry i) (bothRequests T R) (2 * o.price)))

theorem duo_weaken {U : Bool → Edges V → Prop} {p q : ℝ}
    (A : X.PartialBill K P X.paidSitesAll (X.selectedRule L) i U p) (hp : p ≤ q) :
    X.PartialBill K P X.paidSitesAll (X.selectedRule L) i U q := by
  obtain ⟨Q,Y,hq,hY⟩ := A
  exact ⟨Q,Y,hq.trans hp,hY⟩

theorem duo_reverse (H : K.DuoPlan (X.entry i) (bothRequests T R) (2 * o.price)) :
    K.DuoPlan (X.entry i) (bothRequests R T) (2 * o.price) := by
  obtain ⟨Y,A,hY,hl,hq,hA⟩ := H
  exact ⟨Y,A,hY,hl,hq,fun _ _ _ _ _ _ I hd hu hh =>
    (hA _ _ _ _ _ _ I hd hu hh).imp_right Or.symm⟩

include h hi

theorem duo_actual (A : C.DuoDuty (X.entry i) T o) :
    X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T (X.duoCharge i T) := by
  obtain ⟨_,he,ht,_⟩ := A.basic
  exact X.duo_charged h hi L K P ht he A.partner

theorem duo_unpaid_restriction (H : X.DuoUnpaid L K P i) :
    ∃ T o, C.DuoDuty (X.entry i) T o ∧ X.DuoFee i T o ∧
      o.price < X.duoCharge i T ∧ X.DuoOpponent i T o := by
  obtain ⟨T,o,A,hf,hn⟩ := H
  have hh : o.price < X.duoCharge i T := lt_of_not_ge fun hp =>
    hn (X.duo_weaken L K P (X.duo_actual h hi L K P A) (Rat.cast_le.mpr hp))
  exact ⟨T,o,A,hf,hh,X.duo_opponent h hi A hh⟩

theorem duo_total (A : C.DuoDuty (X.entry i) T o) (B : C.DuoDuty (X.entry i) R o)
    (H : K.DuoPlan (X.entry i) (bothRequests T R) (2 * o.price))
    (hc : X.duoCharge i T + X.duoCharge i R ≤ 2 * o.price) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 86 := by
  have hx := X.join_bill K P X.paidSitesAll (X.selectedRule L)
    (X.duo_actual h hi L K P A) (X.duo_actual h hi L K P B)
  apply X.claim_mark K P _ _ (X.finish_duo K P _ _ H _)
  exact X.duo_weaken L K P hx (by rw [← Rat.cast_add]; exact Rat.cast_le.mpr hc)

theorem duo_shortfall (hu : i ∈ X.claimPending) (hr : X.ScarceOpposite i)
    (A : C.ShortDuo (X.entry i) e f g r s) : X.DuoBarrier i := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hu
  have hp : ¬ C.DuoPrime (X.entry i) :=
    fun hv => hc fun K P L => X.duo_prime_claim h hi K P _ _ hv hr
  refine ⟨hp,?_⟩
  unfold Affordable at hc
  push Not at hc
  obtain ⟨K,P,L,hc⟩ := hc
  cases A.outcome h hi K (X.pending_facts (X.page_pending_sub hh)).2.2.1 with
  | prime H => exact False.elim (hp H)
  | pattern H =>
    obtain ⟨T,R,A,hT,hR⟩ := H
    exact False.elim (hc (X.outer_mark h K P _ _ (X.outer_P h hi P _ _ A hT hR) hr))
  | stop H =>
    exfalso
    apply hc
    refine X.claim_mark K P _ _ (X.finish_duo K P _ _ H ?_)
    simpa only [Rat.cast_zero] using X.empty_bill K P X.paidSitesAll (X.selectedRule L) i
  | @one T o A H =>
    have hq : o.price < X.duoCharge i T := lt_of_not_ge fun he =>
      hc (X.claim_mark K P _ _ (X.finish_duo K P _ _ H
        (X.duo_weaken L K P (X.duo_actual h hi L K P A) (Rat.cast_le.mpr he))))
    exact ⟨_,_,A,X.duo_opponent h hi A hq,hq,.inl ⟨K,H⟩⟩
  | @two T R o A B H =>
    have hq : 2 * o.price < X.duoCharge i T + X.duoCharge i R :=
      lt_of_not_ge fun he => hc (X.duo_total h hi L K P A B H he)
    by_cases hs : o.price < X.duoCharge i T
    · exact ⟨_,_,A,X.duo_opponent h hi A hs,hs,.inr ⟨_,B,hq,K,H⟩⟩
    have ht : o.price < X.duoCharge i R := by linarith only [hq,hs]
    exact ⟨_,_,B,X.duo_opponent h hi B ht,ht,
      .inr ⟨_,A,by rwa [add_comm],K,X.duo_reverse K H⟩⟩

end RegularIndex
end
end Tuza.ColorPlan

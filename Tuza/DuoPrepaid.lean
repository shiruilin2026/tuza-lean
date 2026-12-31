import Tuza.DuoPrepaidPattern

/-! # All protected short pairs cost at most 89, and usually at most 86 -/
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
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

include h hi

theorem duo_prepaid_bound (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hm : ∀ w s b c T, ¬M i w s b c T)
    (hs : X.ProtectedEnds D M i) (hq : 86 ≤ q')
    (hl : ∀ p ∈ X.entry i, C.DuoLarge (X.entry i) p → 89 ≤ q')
    (hd : C.DuoDouble (X.entry i) → 89 ≤ q') :
    X.NetClaim K P D L M i q' := by
  have hOne {T o} (B : C.DuoDuty (X.entry i) T o) :
      86 - (o.price : ℝ) + 9 ≤ q' := by
    obtain ⟨p,hp,_,ho⟩ := B.basic
    rcases ho with ho|⟨rfl,H⟩|⟨rfl,H⟩
    · have hh := (Rat.cast_le (K:=ℝ)).mpr ho
      rw [Rat.cast_ofNat] at hh
      linarith only [hq,hh]
    · norm_num [Offer.price,Offer.units]
      exact hl p hp H
    norm_num [Offer.price,Offer.units]
    linarith only [hd H]
  cases A.outcome h hi K hn with
  | stop H =>
    exact X.duo_plan_net K P D L M H (X.empty_bill K P D L i)
      (fun _ _ h => h.elim) hm (by simpa using hq)
  | one B H => exact X.duo_net_one h hi K P D L M B H hm hs (hOne B)
  | @two T R o B E H =>
    by_cases ho : o = .large
    · subst o
      obtain rfl := B.same_large h hi E
      have hu : bothRequests T T = halfRequest T := by funext b U; simp [bothRequests]
      rw [hu] at H
      exact X.duo_net_one h hi K P D L M B H hm hs
        (by norm_num [Offer.price,Offer.units]; linarith only [hq])
    refine X.duo_net_two h hi K P D L M B E H hm hs ?_
    obtain ⟨_,_,_,hh⟩ := B.basic
    rcases hh with hh|⟨he,_⟩|⟨rfl,H₂⟩
    · have hp := (Rat.cast_le (K:=ℝ)).mpr hh
      push_cast at hp ⊢
      linarith only [hp,hq]
    · exact (ho he).elim
    norm_num [Offer.price,Offer.units]
    exact hd H₂
  | pattern H =>
    obtain ⟨_,_,B,ht,hr⟩ := H
    exact X.net_raise K P D L M (X.duo_prepaid_pattern h hi K P D L M A hn B ht hr hm hs) hq
  | prime H =>
    obtain ⟨_,B,H⟩ := H.light h hi K
    exact X.duo_net_one h hi K P D L M B H hm hs (hOne B)

theorem duo_prepaid (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hm : ∀ w s b c T, ¬M i w s b c T)
    (hs : X.ProtectedEnds D M i) : X.NetClaim K P D L M i 89 :=
  X.duo_prepaid_bound h hi K P D L M A hn hm hs (by norm_num) (fun _ _ _ => le_rfl)
    (fun _ => le_rfl)

end RegularIndex
end
end Tuza.ColorPlan

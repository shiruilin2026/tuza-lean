import Tuza.DuoUniform

/-! # Two singleton lists without any condition on dispensable neighbors -/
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

include h hi

theorem duo_unrestricted (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i 107 ∨ ∃ T W, C.PatternP (X.entry i) T W := by
  have hf {T o} (H : C.DuoDuty (X.entry i) T o) : X.HeadBill K P D L i T 18 := by
    obtain ⟨e,he,ht,_⟩ := H.basic
    exact X.duo_any_full h K P D L ht he
  by_cases ho : ∃ T W, C.PatternP (X.entry i) T W
  · exact .inr ho
  left
  cases A.outcome h hi K hn with
  | stop H =>
    exact X.duo_finish_at K P D L H (X.empty_bill K P D L i) (by norm_num)
  | @one T o B H =>
    have hv : 6 ≤ o.price := by cases o <;> decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (hf B) (by push_cast at hh; linarith only [hh])
  | @two T R o B E H =>
    by_cases he : o = .large
    · subst o
      obtain rfl := B.same_large h hi E
      have hh : X.PartialBill K P D L i (bothRequests T T) 18 := by
        have hh : bothRequests T T = halfRequest T := by funext b U; simp [bothRequests]
        rw [hh]
        exact hf B
      exact X.duo_finish_at K P D L H hh (by norm_num [Offer.price,Offer.units])
    have hv : 15 ≤ 2 * o.price := by cases o <;> first | contradiction | decide +kernel
    have hh := (Rat.cast_le (K := ℝ)).mpr hv
    exact X.duo_finish_at K P D L H (X.join_bill K P D L (hf B) (hf E))
      (by push_cast at hh ⊢; linarith only [hh])
  | pattern H =>
    obtain ⟨_,_,B,_⟩ := H
    exact False.elim (ho ⟨_,_,B⟩)
  | prime H =>
    obtain ⟨T,A',R⟩ := H.light h hi K
    exact X.duo_finish_at K P D L R (hf A') (by norm_num [Offer.price,Offer.units])

end RegularIndex
end
end Tuza.ColorPlan

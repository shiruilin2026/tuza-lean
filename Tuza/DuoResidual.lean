import Tuza.DuoClaims
import Tuza.DuoConsent

/-! # Remaining opponents at two singleton lists after purchasing the tickets -/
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

def DuoResidual (i : Fin (singleCount F)) : Prop :=
  ((C.OuterDesignations (X.entry i) ∨ C.DuoPrime (X.entry i)) ∧
    ¬X.ScarceOpposite i) ∨
  (¬ C.DuoPrime (X.entry i) ∧
    ∃ T o, C.DuoDuty (X.entry i) T o ∧ X.DuoFee i T o ∧
      (¬ X.Cleared ∅ i T ∨ ∃ L : C.KLabels X.shortMembers,
        o.price < X.headRate X.paidSitesAll (X.selectedRule L) i T))

include h hi

theorem duo_pending (hu : i ∈ X.claimPending) (A : C.ShortDuo (X.entry i) e f g r s) :
    X.DuoResidual i := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hu
  by_cases hp : C.DuoPrime (X.entry i)
  · exact .inl ⟨.inr hp,fun hr => hc fun K P L => X.duo_prime_claim h hi K P _ _ hp hr⟩
  unfold Affordable at hc
  push Not at hc
  obtain ⟨K,P,L,hc⟩ := hc
  rcases X.duo_claims h hi L K P hh A with H|⟨H,hr⟩|⟨T,o,H,hF,hn⟩
  · exact False.elim (hc H)
  · exact .inl ⟨.inl H,hr⟩
  refine .inr ⟨hp,T,o,H,hF,or_iff_not_imp_left.mpr fun hd => ⟨L,?_⟩⟩
  obtain ⟨b,hb,ht,_⟩ := H.basic
  exact lt_of_not_ge fun hq => hn
    (X.head_estimate h hi K P _ _ ht hb H.partner (not_not.mp hd) (by exact_mod_cast hq))

end RegularIndex
end
end Tuza.ColorPlan

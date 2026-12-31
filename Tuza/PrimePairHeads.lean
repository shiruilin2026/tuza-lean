import Tuza.PrimePairMutual

/-! # Three-cover bounds for a pair of ordinary designations -/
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






include h hi

theorem strong_pair_heads (hu : i ∈ X.claimPending) (A : C.PatternP (X.entry i) T U)
    (E : OpenTriad G F T) (J : OpenTriad G F U) :
    X.HeadPrices i (203/2) (149/2) 86 ∨ X.HeadPrices i 96 87 85 ∨
      X.HeadPrices i 95 86 86 ∨ X.HeadPrices i 86 86 86 := by
  have H := X.pair_heads_three h hi hu A E J
  by_cases h₁ : X.promised i T ∧ X.promised i U
  · left
    norm_num [pairTarget,h₁.1,h₁.2] at H
    exact H
  right
  by_cases h₂ : X.promised i T ∨ X.promised i U
  case neg =>
    right
    right
    norm_num [pairTarget,(not_or.mp h₂).1,(not_or.mp h₂).2] at H
    exact H
  have hp : X.HeadPrices i 96 87 86 := by
    rw [pairTarget,pairTarget,ite_eq_right h₁,ite_eq_right h₁,
        ite_eq_left h₂,ite_eq_left h₂] at H
    norm_num at H
    exact H
  by_cases hm : X.OneMutual X.paidSitesAll i T U
  · right
    left
    intro K P Z N
    have ha := X.head_mutual h hi K P _ (X.reserveSelected Z N) false A E J hm
    have hb := X.head_mutual h hi K P _ (X.reserveSelected Z N) true A E J hm
    norm_num at ha hb
    exact ⟨X.paid_free K P _ _ ha _ (fun _ _ _ _ _ => id),hb,(hp K P Z N).2.2⟩
  left
  obtain ⟨ht,hv⟩ : X.outerType X.paidSitesAll i T ≠ .mutual ∧
      X.outerType X.paidSitesAll i U ≠ .mutual := by
    rcases h₂ with ht|hv
    · exact ⟨by rw [X.promised_tails h hi _ hu ht]; decide,
        fun hh => hm (.inl ⟨ht,(fun hx => h₁ ⟨ht,hx⟩),hh⟩)⟩
    exact ⟨fun hh => hm (.inr ⟨hv,(fun hx => h₁ ⟨hx,hv⟩),hh⟩),
      by rw [X.promised_tails h hi _ hu hv]; decide⟩
  intro K P Z N
  obtain ⟨ha,hb,_⟩ := hp K P Z N
  exact ⟨ha,hb,X.assisted_outer h K P _ _ (X.prime_outer_P h hi P _ _ A E J ht hv)⟩

end
end Tuza.ColorPlan.RegularIndex

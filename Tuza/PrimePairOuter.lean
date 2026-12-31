import Tuza.HeadMix
import Tuza.DuoGiverWeak

/-! # Strong simultaneous payment when neither designation splits with a partner -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
variable {U W Z R : Finset (Sym2 V)} {p q d t : Sym2 V}
    {X Y L M : Event V} {I : Type*} [Fintype I] [DecidableEq I]
open Tuza.Credits (Permission)

theorem PatternP.strong_pay (D : C.PatternP S T U) (A : Consent I V)
    (P Q : Permission) (u v : Bool) {i j : I} (hne : i ≠ j)
    (hn : P ≠ .mutual) (hm : Q ≠ .mutual)
    (ha : A T = issued P u i) (hb : A U = issued Q v j) :
    C.WithConsent S A (85 - P.fee - Q.fee) := by
  obtain ⟨e,r,he,⟨X,Y,H⟩,hh⟩ := D.rules
  let L := Tuza.Requests.long I e
  let R := cancelPair (A T) (A U) X Y r
  refine ⟨fun b s c => L b s c ∪ R b s c,?_,?_⟩
  · have hl : bill L = 58 := long_edge_bill I he
    have hr : 58 + bill R + P.fee + Q.fee ≤ 85 := by
      unfold R
      rw [ha,hb]
      have hp := H.rates.price (issued P u i) (issued Q v j) r
      rw [units_issue,units_issue,units_joint P Q u v hne] at hp
      have hnum : 58 + (87/2 - (116 * P.prob + 116 * Q.prob +
          116 * Credits.jointFloor P Q)/8) + P.fee + Q.fee ≤ 85 := by
        cases P <;> cases Q <;> first | contradiction | decide +kernel
      linarith only [hp,hnum]
    linarith only [bill_union L R,hl,hr]
  intro K b σ c s W g k J hn hd
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hd
  have hp := H.protects (A T) (A U) K b σ c s
  rcases hh J with hge|rfl|rfl
  · subst g
    have hm : e ∈ W := by
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := J
      simp
    exact False.elim (disjoint_left.mp hl hm (mem_buy (J.unpaid hn).1))
  · exact ⟨D.first,hp.1 hn hr⟩
  exact ⟨D.second,hp.2 hn hr⟩

end
end Tuza.ColorPlan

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

theorem promised_tails (hu : i ∈ X.claimPending) (hp : X.promised i T) :
    X.outerType D i T = .tails := by
  obtain ⟨hn,j,hj,f,k,I,_,hd⟩ := hp
  have hji : j ≠ i := by
    rintro rfl
    exact disjoint_left.mp (X.reserve_disjoint h hi) hu (X.givers_sub hj)
  have hj' : j ∈ X.outsideSites := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hm
    obtain ⟨_,e,he,Y⟩ := mem_filter.mp (X.regular_strong hm)
    exact (X.giver_weak h hi hj).2.1 e he Y
  have hf : X.FacingDisp i T := ⟨j,hj',hji,X.incident_meets I,hd⟩
  rw [outerType,ite_eq_right hn,ite_eq_left (.inr hf)]

theorem prime_outer_P (A : C.PatternP (X.entry i) T U) (E : OpenTriad G F T)
    (H : OpenTriad G F U) (ht : X.outerType D i T ≠ .mutual)
    (hu : X.outerType D i U ≠ .mutual) : X.OuterBill P D L i 85 := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := A.rules
  refine X.outer_short P D L ?_ (A.strong_pay (X.outerConsent D i Q) _ _ _ _ J.distinct ht hu
    (X.outer_full D Q E (fun c => hT c (.inl rfl)))
    (X.outer_full D Q H (fun c => hU c (.inl rfl))))
  rw [X.outer_fee,X.outer_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

end
end Tuza.ColorPlan.RegularIndex

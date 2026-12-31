import Tuza.OrdinaryWide

/-! # Payments at designated singles with explicit obligations at the other end -/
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

abbrev Consent (I V : Type*) := Finset (Sym2 V) → Gate I

def WithConsent (C : ColorPlan G F) (S : Finset (Sym2 V)) (A : Consent I V) (price : ℚ) :=
  ∃ P : Purchase I V, bill P ≤ price ∧
    ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence S T e k → ¬K.secured b σ c T →
      Disjoint T (P b s c) → SinglePartner F S T ∧ A T b s

theorem long_edge_bill (I : Type*) [DecidableEq I] [Fintype I] (he : e ∈ G.edgeSet) :
    bill (Tuza.Requests.long I e) = 58 := by
  induction e using Sym2.ind with | h x y =>
  exact long_bill I (show G.Adj x y from he).ne.symm

theorem PatternP.pay (D : C.PatternP S T U) (A : Consent I V)
    (P Q : Permission) (u v : Bool) {i j : I} (hne : i ≠ j)
    (ha : A T = issued P u i) (hb : A U = issued Q v j) :
    C.WithConsent S A (86 - P.fee - Q.fee) := by
  obtain ⟨e,r,he,⟨X,Y,H⟩,hh⟩ := D.rules
  let L := Tuza.Requests.long I e
  let R := cancelPair (A T) (A U) X Y r
  refine ⟨fun b s c => L b s c ∪ R b s c,?_,?_⟩
  · have hl : bill L = 58 := long_edge_bill I he
    have hr : 58 + bill R + P.fee + Q.fee ≤ 86 := by
      unfold R
      rw [ha,hb]
      exact H.rates.ordinary P Q u v hne r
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

theorem PatternO.pay (D : C.PatternO S T) (A : Consent I V)
    {u : ℚ} (hq : 11/2 ≤ units (A T)/8 - u) :
    C.WithConsent S A (163/2 - u) := by
  obtain ⟨r,t,U,W,Z,⟨X,Y,H⟩,⟨L,M,J⟩,hh⟩ := D.rules
  let N := noneAllowed I
  refine ⟨fun b s c => cancelPair (A T) N X Y r b s c ∪ cancelPair N N L M t b s c,
    by linarith only [H.rates.class_O J.rates hq r t],?_⟩
  intro K b σ c s R g k E hn hd
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hd
  have hp := H.protects (A T) N K b σ c s
  have hj := J.protects N N K b σ c s
  rcases hh E with rfl|rfl|rfl|rfl
  · exact ⟨D.designated,hp.1 hn hl⟩
  · exact False.elim (hp.2 hn hl)
  · exact False.elim (hj.1 hn hr)
  exact False.elim (hj.2 hn hr)

include h in
theorem PatternM.pay (D : C.PatternM S T U W Z e r) (A : Consent I V)
    (a b d : Gate I) (u v w : ℚ)
    (hA : ∀ b s, a b s → SinglePartner F S T ∧ A T b s)
    (hB : ∀ s, b true s → A W true s)
    (hD : ∀ s, d true s → SinglePartner F S Z ∧ A Z true s)
    (gain : 13/2 ≤ (units a + units (onHeads b) + units (onHeads d))/8 - u - v - w) :
    C.WithConsent S A (86 - u - v - w) := by
  obtain ⟨X,Y,H⟩ := D.short
  obtain ⟨L,M,J⟩ := D.long
  let N := noneAllowed I
  refine ⟨fun coin s c => cancelPair a N X Y r coin s c ∪ longPair b d L M e coin s c,
    by linarith only [H.rates.class_M J.rates D.edge gain r],?_⟩
  intro K coin σ c s R g k E hn hd
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hd
  have hp := H.protects a N K coin σ c s
  rcases D.paid E with rfl|rfl|rfl
  · exact hA _ _ (hp.1 hn hl)
  · exact False.elim (hp.2 hn hl)
  obtain ⟨hc,ht⟩ := disjoint_union_right.mp hr
  cases coin
  · have hm : g ∈ R := by
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := E
      simp
    exact False.elim (disjoint_left.mp ht hm (mem_buy ⟨rfl,(E.unpaid hn).1⟩))
  have hR := no_base_head h D.base E hn
  rw [D.lists,mem_insert,mem_singleton] at hR
  have hj := J.protects (includeTails b) (includeTails d) K true σ c s
  rcases hR with rfl|rfl
  · exact ⟨D.designation.1,hB s ((hj.1 hn hc).resolve_left (by decide))⟩
  exact hD s ((hj.2 hn hc).resolve_left (by decide))

end
end Tuza.ColorPlan

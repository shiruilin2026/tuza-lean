import Tuza.PagePolicy

/-! # Paying P, O and M against simultaneous choices of pages and priorities -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)


def KeptPatterns (i : Fin (singleCount F)) : Prop :=
  (∃ T U, C.PatternP (X.entry i) T U ∧ X.Cleared ∅ i T ∧ X.Cleared ∅ i U) ∨
  (∃ T, C.PatternO (X.entry i) T ∧ X.Cleared ∅ i T) ∨
  (∃ T U W Z e r, C.PatternM (X.entry i) T U W Z e r ∧ C.AtM (X.entry i) e ∧
    ((SinglePartner F (X.entry i) Z) ∨
     (SinglePartner F (X.entry i) T ∧ X.Cleared ∅ i T)))

def FullOffer (i : Fin (singleCount F)) :=
  ∀ ⦃e T⦄, C.AtM (X.entry i) e → T ∈ C.basicTriangles e → X.OpenHalf D L i T

def pairedConsent (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.poolConsent D i Q T b s ∧ X.Cleared ∅ i T

theorem paired_full (Q : X.Orders) (E : X.Cleared ∅ i T) (H : ∀ b, X.fulfills i T Q b) :
    X.pairedConsent D i Q T = issued (X.poolType D i T) (X.splitSide i T) T := by
  rw [← X.pool_full D Q H]
  funext b s
  exact propext (and_iff_left E)

include h

theorem paired_bill {q : ℝ} {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q)
    (A : C.WithConsent (X.entry i) (X.pairedConsent D i Q) p) :
    X.PageBill P D L i q := by
  obtain ⟨B,hb,hc⟩ := A
  refine X.page_actual h P D L (Q := Q) (B := fun _ => B) ?_ ?_
  · rw [Fintype.expect_const]
    exact (add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H
  intro w K b σ c s T e k I hn hs
  obtain ⟨hp,⟨hf,hg⟩,he⟩ := hc K b σ c s T e k I hn hs
  exact ⟨hp,hf,he,.inl hg⟩

include hi

theorem page_P (A : C.PatternP (X.entry i) T U) (E : X.Cleared ∅ i T)
    (H : X.Cleared ∅ i U) : X.PageBill P D L i 86 := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := A.rules
  refine X.paired_bill h P D L ?_ (A.pay (X.pairedConsent D i Q) _ _ _ _ J.distinct
    (X.paired_full D Q E (fun c => hT c (.inl rfl)))
    (X.paired_full D Q H (fun c => hU c (.inl rfl))))
  rw [X.pool_fee,X.pool_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

theorem page_O (A : C.PatternO (X.entry i) T) (E : X.Cleared ∅ i T) :
    X.PageBill P D L i 86 := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hA : X.pairedConsent D i Q T = X.poolGate D i T :=
    X.paired_full D Q E fun c => hT c (.inl rfl)
  have hg := X.pool_gain D i T
  rw [← hA] at hg
  refine X.paired_bill h P D L ?_ (A.pay (X.pairedConsent D i Q) hg)
  push_cast
  linarith only [hQ]

theorem page_M (A : C.PatternM (X.entry i) T U W Z e r) (H : C.AtM (X.entry i) e)
    (B : X.FullOffer D L i)
    (hz : SinglePartner F (X.entry i) Z ∨ (SinglePartner F (X.entry i) T ∧ X.Cleared ∅ i T)) :
    X.PageBill P D L i 86 := by
  have hW : W ∈ C.basicTriangles e := by rw [A.lists]; simp
  have h₁ : X.Cleared ∅ i W := fun _ _ _ _ hn => False.elim (X.M_indispensable h hi H hW hn)
  rcases hz with hZ|⟨hT,hTE⟩
  · have hZ' : Z ∈ C.basicTriangles e := by rw [A.lists]; simp
    have h₂ : X.Cleared ∅ i Z := fun _ _ _ _ hn => False.elim (X.M_indispensable h hi H hZ' hn)
    obtain ⟨Q,hQ,hw,hz⟩ := X.route_pair h hi P i W Z false false
    obtain ⟨M,hM,hc⟩ := A.two_long h (X.jointConsent D L i Q)
      (X.jointGate D L i W) (X.jointGate D L i Z) hZ
      (fun _ _ hg => ⟨hw true (.inr rfl),h₁,.inr ⟨rfl,hg⟩⟩)
      (fun _ _ hg => ⟨hz true (.inr rfl),h₂,.inr ⟨rfl,hg⟩⟩)
      (X.joint_gain D L (B H hW)) (X.joint_gain D L (B H hZ'))
    refine X.page_actual h P D L ?_ hc
    have hM' := (Rat.cast_le (K := ℝ)).mpr hM
    push_cast at hQ hM' ⊢
    linarith only [hQ,hM']
  obtain ⟨Q,hQ,ht,hw⟩ := X.route_pair h hi P i T W true false
  obtain ⟨M,hM,hc⟩ := A.one_long h (X.jointConsent D L i Q)
    (fun _ => X.poolGate D i T) (X.jointGate D L i W) (α := X.designationFee i T true) hT
    (fun _ b _ hg => ⟨ht b (.inl rfl),hTE,.inl hg⟩)
    (fun _ _ hg => ⟨hw true (.inr rfl),h₁,.inr ⟨rfl,hg⟩⟩)
    (by rw [Fintype.expect_const]; exact X.pool_gain D i T) (X.joint_gain D L (B H hW))
  refine X.page_actual h P D L ?_ hc
  have hM' := (Rat.cast_le (K := ℝ)).mpr hM
  push_cast at hQ hM' ⊢
  linarith only [hQ,hM']

theorem page_ordinary (A : X.KeptPatterns i) (H : X.FullOffer D L i) :
    X.PageBill P D L i 86 := by
  rcases A with ⟨_,_,A,E,B⟩|⟨_,A,E⟩|⟨_,_,_,_,_,_,A,B,hz⟩
  · exact X.page_P h hi P D L A E B
  · exact X.page_O h hi P D L A E
  exact X.page_M h hi P D L A B H hz

end
end Tuza.ColorPlan.RegularIndex

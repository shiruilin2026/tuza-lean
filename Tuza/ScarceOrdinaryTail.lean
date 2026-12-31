import Tuza.OuterConsent

/-! # Paying the short designations and retaining the M joint draw -/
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
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)


include h hi

theorem outer_P (A : C.PatternP (X.entry i) T U) (E : OpenTriad G F T)
    (H : OpenTriad G F U) : X.OuterBill P D L i 86 := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := A.rules
  refine X.outer_short P D L ?_ (A.pay (X.outerConsent D i Q) _ _ _ _ J.distinct
    (X.outer_full D Q E (fun c => hT c (.inl rfl)))
    (X.outer_full D Q H (fun c => hU c (.inl rfl))))
  rw [X.outer_fee,X.outer_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

theorem outer_O (A : C.PatternO (X.entry i) T) (E : OpenTriad G F T) :
    X.OuterBill P D L i 86 := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hA : X.outerConsent D i Q T = X.outerGate D i T :=
    X.outer_full D Q E fun c => hT c (.inl rfl)
  have hg := X.outer_gain D i T
  rw [← hA] at hg
  refine X.outer_short P D L ?_ (A.pay (X.outerConsent D i Q) hg)
  push_cast
  linarith only [hQ]

theorem outer_M (A : C.PatternM (X.entry i) T U W Z e r) (H : C.AtM (X.entry i) e)
    (B : X.FullOffer D L i)
    (hTE : OpenTriad G F T) :
    X.OuterBill P D L i 86 := by
  have hW : W ∈ C.basicTriangles e := by rw [A.lists]; simp
  have h₁ := X.M_indispensable h hi H hW
  rcases A.designation.2 with hZ|hT
  · have hZ' : Z ∈ C.basicTriangles e := by rw [A.lists]; simp
    have h₂ := X.M_indispensable h hi H hZ'
    obtain ⟨Q,hQ,hw,hz⟩ := X.route_pair h hi P i W Z false false
    obtain ⟨M,hM,hc⟩ := A.two_long h (X.outerJoint D L i Q)
      (X.jointGate D L i W) (X.jointGate D L i Z) hZ
      (fun _ _ hg => .inr ⟨hw true (.inr rfl),h₁,rfl,hg⟩)
      (fun _ _ hg => .inr ⟨hz true (.inr rfl),h₂,rfl,hg⟩)
      (X.joint_gain D L (B H hW)) (X.joint_gain D L (B H hZ'))
    refine ⟨Q,M,?_,hc⟩
    have hM' := (Rat.cast_le (K := ℝ)).mpr hM
    push_cast at hQ hM' ⊢
    linarith only [hQ,hM']
  obtain ⟨Q,hQ,ht,hw⟩ := X.route_pair h hi P i T W true false
  obtain ⟨M,hM,hc⟩ := A.one_long h (X.outerJoint D L i Q)
    (fun _ => X.outerGate D i T) (X.jointGate D L i W) (α := X.designationFee i T true) hT
    (fun _ b _ hg => .inl ⟨⟨ht b (.inl rfl),hg⟩,hTE⟩)
    (fun _ _ hg => .inr ⟨hw true (.inr rfl),h₁,rfl,hg⟩)
    (by rw [Fintype.expect_const]; exact X.outer_gain D i T) (X.joint_gain D L (B H hW))
  refine ⟨Q,M,?_,hc⟩
  have hM' := (Rat.cast_le (K := ℝ)).mpr hM
  push_cast at hQ hM' ⊢
  linarith only [hQ,hM']


theorem outer_ordinary (A : C.OuterDesignations (X.entry i)) (H : X.FullOffer D L i) :
    X.OuterBill P D L i 86 := by
  rcases A with ⟨_,_,A,E,B⟩|⟨_,A,E⟩|⟨_,_,_,_,_,_,A,B,hT⟩
  · exact X.outer_P h hi P D L A E B
  · exact X.outer_O h hi P D L A E
  exact X.outer_M h hi P D L A B H hT

theorem outer_claim (A : C.OuterDesignations (X.entry i)) (H : X.FullOffer D L i)
    (hr : X.ScarceOpposite i) : X.MarkClaim K P D L i 86 :=
  X.outer_mark h K P D L (X.outer_ordinary h hi P D L A H) hr

end
end Tuza.ColorPlan.RegularIndex

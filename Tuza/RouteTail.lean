import Tuza.RoutePatterns

/-! # Routing with the dispensable-incidence exception (§14)
Take permission only on tails when the opposite incidence is
dispensable. Regular partners receive actual orders. All other
unpaid contacts have the original complementary fair split. -/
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

def guardedType (i : Fin (singleCount F)) (T : Edges V) : Permission :=
  if X.ToRegular i T then .paid else if X.FacingDisp i T then .tails else .mutual

def guarded (i : Fin (singleCount F)) (T : Edges V) :=
  issued (X.guardedType i T) (X.splitSide i T) T

def guardedRoute (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ X.guarded i T b s

/-- The exact local coverage condition. The second alternative describes
a transversal partner whose tails coverage is needed. -/
def Instructs (i : Fin (singleCount F)) (Q : X.Orders) (A : SplitPurchase V) :=
  ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬K.secured b σ c T → Disjoint T (A b s c) →
    X.fulfills i T Q b ∧ (¬X.ToRegular i T →
      (X.AdjacentSite i T X.outsideSites ∧ X.grants i T b s) ∨
      (b = false ∧ ∃ j ∈ X.outsideSites, j ≠ i ∧ C.Dispensable (X.entry j) T ∧
        ∃ f, C.Incidence (X.entry j) T f k))

def TailAuthorized (P : X.Plans) (i : Fin (singleCount F)) (q : ℝ) :=
  ∃ Q A, X.totalOrders P Q + (Tuza.Requests.bill A : ℝ) ≤ q ∧ X.Instructs i Q A

theorem guarded_fee (i : Fin (singleCount F)) (T : Edges V) :
    (X.guardedType i T).fee = X.designationFee i T true := by
  unfold guardedType designationFee
  split_ifs <;> norm_num [Permission.fee] at *

theorem guarded_gain (i : Fin (singleCount F)) (T : Edges V) :
    11/2 ≤ units (X.guarded i T)/8 - X.designationFee i T true := by
  rw [guarded,units_issue,← X.guarded_fee]
  linarith only [Credits.single_gain (X.guardedType i T)]

theorem guarded_full (Q : X.Orders) (H : ∀ b, X.fulfills i T Q b) :
    X.guardedRoute i Q T = issued (X.guardedType i T) (X.splitSide i T) T := by
  funext b s
  exact propext (and_iff_right (H b))

include h

theorem guarded_payment {q : ℝ} {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q)
    (A : C.WithConsent (X.entry i) (X.guardedRoute i Q) p) :
    X.TailAuthorized P i q := by
  obtain ⟨B,hb,hc⟩ := A
  refine ⟨Q,B,(add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H,?_⟩
  intro K b σ c s T e k I hn hd
  obtain ⟨hp,hf,hg⟩ := hc K b σ c s T e k I hn hd
  refine ⟨hf,fun ht => ?_⟩
  by_cases he : X.FacingDisp i T
  · have hb : b = false := by simpa [guarded,guardedType,ht,he,issued,allow] using hg
    obtain ⟨j,hj,hji,f,r,_,_,J⟩ := X.opposite_outside h I hp ht
    have hh : C.Dispensable (X.entry j) T := by
      by_contra hD
      exact (X.adjacent_iff h I hp ht).mp ⟨_,hj,hji,hD,f,k,J⟩ he
    exact .inr ⟨hb,_,hj,hji,hh,f,J⟩
  refine .inl ⟨(X.adjacent_iff h I hp ht).mpr he,?_⟩
  simpa [guarded,guardedType,ht,he,grants,splitRule] using hg

theorem tail_strict {q : ℝ} (E : X.Eligible i)
    (A : X.TailAuthorized P i q) : X.Authorized P i q := by
  obtain ⟨Q,B,hb,hA⟩ := A
  refine ⟨Q,B,hb,?_⟩
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨hf,hg⟩ := hA K b σ c s T e k I hn hdis
  refine ⟨hf,fun ht => (hg ht).resolve_right ?_⟩
  rintro ⟨_,j,hj,hji,hD,_,J⟩
  exact (X.eligible_iff h).mp E I hd ⟨j,hj,hji,X.incident_meets J,hD⟩

include hi

theorem guarded_P (D : C.PatternP (X.entry i) T U) : X.TailAuthorized P i 86 := by
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := D.rules
  refine X.guarded_payment h P ?_ (D.pay (X.guardedRoute i Q) _ _ _ _ J.distinct
    (X.guarded_full Q (fun c => hT c (.inl rfl)))
    (X.guarded_full Q (fun c => hU c (.inl rfl))))
  rw [X.guarded_fee,X.guarded_fee]
  push_cast at hQ ⊢
  linarith only [hQ]

theorem guarded_O (D : C.PatternO (X.entry i) T) : X.TailAuthorized P i 86 := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hA : X.guardedRoute i Q T = X.guarded i T := X.guarded_full Q fun c => hT c (.inl rfl)
  have hg := X.guarded_gain i T
  rw [← hA] at hg
  refine X.guarded_payment h P ?_ (D.pay (X.guardedRoute i Q) hg)
  push_cast
  linarith only [hQ]

theorem guarded_head (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e) :
    9/2 ≤ units (onHeads (X.guarded i T))/8 - X.designationFee i T false := by
  simpa [guarded,guardedType,X.M_indispensable h hi A ht,permit,issuedType]
    using X.permit_head i T

theorem guarded_M (D : C.PatternM (X.entry i) T U W Z e r) (A : C.AtM (X.entry i) e) :
    X.TailAuthorized P i 86 := by
  let N := noneAllowed (ContactIndex V)
  have h₁ : W ∈ C.basicTriangles e := by rw [D.lists]; simp
  have h₂ : Z ∈ C.basicTriangles e := by rw [D.lists]; simp
  rcases D.designation.2 with hZ|hT
  · obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    have hg : 13/2 ≤ (units N + units (onHeads (X.guarded i W)) +
        units (onHeads (X.guarded i Z)))/8 - 0 - X.designationFee i W false - X.designationFee i Z false := by
      rw [show units N = 0 from units_none]
      linarith only [X.guarded_head h hi A h₁,X.guarded_head h hi A h₂]
    refine X.guarded_payment h P ?_ (D.pay h (X.guardedRoute i Q) N _ _ _ _ _
      (fun _ _ h => False.elim h) (fun _ h => ⟨hW true (.inr rfl),h⟩)
      (fun _ h => ⟨hZ,hZ' true (.inr rfl),h⟩) hg)
    push_cast at hQ ⊢
    linarith only [hQ]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  have hg : 13/2 ≤ (units (X.guarded i T) + units (onHeads (X.guarded i W)) +
      units (onHeads N))/8 - X.designationFee i T true - X.designationFee i W false - 0 := by
    linarith only [X.guarded_gain i T,X.guarded_head h hi A h₁,units_nonneg (onHeads N)]
  refine X.guarded_payment h P ?_ (D.pay h (X.guardedRoute i Q) _ _ N _ _ _
    (fun b _ h => ⟨hT,hT' b (.inl rfl),h⟩) (fun _ h => ⟨hW true (.inr rfl),h⟩)
    (fun _ h => False.elim h) hg)
  push_cast at hQ ⊢
  linarith only [hQ]

theorem guarded_ordinary (D : C.RealDesignations (X.entry i)) :
    X.TailAuthorized P i 86 := by
  rcases D with ⟨_,_,D⟩|⟨_,D⟩|⟨_,_,_,_,_,_,D,A⟩
  · exact X.guarded_P h hi P D
  · exact X.guarded_O h hi P D
  exact X.guarded_M h hi P D A

end
end Tuza.ColorPlan.RegularIndex

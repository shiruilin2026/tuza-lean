import Tuza.ActiveObstruction
import Tuza.ScarceGroup

/-! # One shared draw of the §20 order and all K pages
The delegation rule is a function of this draw, which is
independent of the coloring and the complementary contact splits. -/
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

abbrev JointDraw (V : Type*) := Order V × PageDraw V

variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

def PageTeam (p : ℝ) : Prop :=
  ∃ q : JointDraw V → ℝ, (𝔼 w, q w) ≤ p ∧ ∀ w, X.Team K P D (L w) (q w)

def OnDraw (H : GroupLaw V) (i : Fin (singleCount F)) (Q : X.Orders)
    (B : SplitPurchase V) : Prop :=
  ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (B b s c) →
    X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
      if X.Near D i T then b = false ∨ ¬ X.Delegates D H i T else X.grants i T b s)

def OnBill (H : GroupLaw V) (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ Q B, X.totalOrders P Q + (Tuza.Requests.bill B : ℝ) ≤ p ∧ X.OnDraw D H i Q B

def PageBill (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ q : JointDraw V → ℝ, (𝔼 w, q w) ≤ p ∧ ∀ w, X.OnBill P D (L w) i (q w)

def OpenHalf (i : Fin (singleCount F)) (T : Edges V) :=
  1/2 ≤ 𝔼 w, bit (¬ X.Delegates D (L w) i T)

def jointGate (i : Fin (singleCount F)) (T : Edges V) (w : JointDraw V) :
    Gate (ContactIndex V) :=
  if X.ToRegular i T then X.permit i T
  else if X.Near D i T then selectHead _ (fun w => ¬X.Delegates D (L w) i T) w
  else X.permit i T

def jointConsent (i : Fin (singleCount F)) (Q : X.Orders)
    (w : JointDraw V) : Consent (ContactIndex V) V :=
  fun T b s =>
    (X.fulfills i T Q b ∧ X.Cleared ∅ i T ∧
      (X.poolGate D i T b s ∨ (b = true ∧ X.jointGate D L i T w b s)))

theorem page_constant {p : ℝ} (H : X.Contributes P D i p) : X.PageBill P D L i p := by
  obtain ⟨Q,B,hp,H⟩ := H
  refine ⟨fun _ => p,by simp,fun w => ⟨Q,B,hp,?_⟩⟩
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hf,hq⟩ := H K b σ c s T e k I hd hn hs
  refine ⟨hf,fun ht => ⟨(hq ht).1,?_⟩⟩
  have hg := (hq ht).2
  split at hg <;> simp_all only [↓reduceIte,true_or]

theorem joint_gain (H : X.OpenHalf D L i T) :
    HeadSaving (X.jointGate D L i T) (X.designationFee i T false) := by
  by_cases hh : X.ToRegular i T ∨ ¬ X.Near D i T
  · have he : X.jointGate D L i T = fun _ => X.permit i T := by
      funext w
      unfold jointGate; split_ifs <;> tauto
    rw [he,HeadSaving,Fintype.expect_const]
    linarith only [X.permit_head i T]
  push Not at hh
  have he : X.jointGate D L i T =
      selectHead (ContactIndex V) (fun w => ¬ X.Delegates D (L w) i T) := by
    funext w
    simp only [jointGate,hh.1,hh.2,↓reduceIte]
  rw [he,designationFee,ite_eq_right hh.1]
  exact selection_saves (ContactIndex V) _ H

include h

theorem page_actual {Q : X.Orders} {p : ℝ}
    {B : JointDraw V → SplitPurchase V}
    (H : X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (B w)) : ℝ) ≤ p)
    (hc : ∀ w (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
       ¬K.secured b σ c T → Disjoint T (B w b s c) →
       SinglePartner F (X.entry i) T ∧ X.jointConsent D L i Q w T b s) :
    X.PageBill P D L i p := by
  refine ⟨fun w => X.totalOrders P Q + (Tuza.Requests.bill (B w) : ℝ),?_,fun w => ⟨Q,B w,le_rfl,?_⟩⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    simpa [Fintype.expect_eq_sum_div_card] using H
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hp,hf,hE,hg⟩ := hc w K b σ c s T e k I hn hs
  refine ⟨hf,fun ht => ⟨(X.adjacent_iff h I hp ht).mpr
    (fun hh => by simpa [Near] using hE I hd hh),?_⟩⟩
  by_cases hm : X.Near D i T
  · rw [ite_eq_left hm]
    rcases hg with hg|⟨rfl,hg⟩
    · exact .inl (by simpa [poolGate,poolType,ht,hm,issued,allow] using hg)
    exact .inr (by simpa [jointGate,ht,hm,selectHead] using hg)
  rw [ite_eq_right hm]
  rcases hg with hg|⟨rfl,hg⟩
  · simpa [poolGate,poolType,ht,hm,grants,splitRule] using hg
  simpa [jointGate,ht,hm,permit,issuedType,grants,splitRule] using hg

end
end Tuza.ColorPlan.RegularIndex

import Tuza.RegularRoute
import Tuza.OrdinarySavings

/-! # Coverage conditions for sites with and without regular neighbors -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

def Eligible (i : Fin (singleCount F)) :=
  ∀ ⦃T e k⦄, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
    SinglePartner F (X.entry i) T → ¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites

def Authorizes (i : Fin (singleCount F)) (Q : X.Orders) (A : SplitPurchase V) :=
  ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A b s c) →
    X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧ X.grants i T b s)

def Authorized (P : X.Plans) (i : Fin (singleCount F)) (q : ℝ) :=
  ∃ Q A, X.totalOrders P Q + (Tuza.Requests.bill A : ℝ) ≤ q ∧ X.Authorizes i Q A

def routePrice (i : Fin (singleCount F)) : ℝ :=
  if C.Designations (X.entry i) ∧ X.Eligible i then min 86 (X.choicePrice i) else X.choicePrice i

def routeGap := ∑ i ∈ X.further, (X.routePrice i - 86)

theorem route_le : X.routeGap ≤ X.residualGap := by
  refine sum_le_sum fun i _ => sub_le_sub ?_ le_rfl
  unfold routePrice
  split
  · exact min_le_right _ _
  exact le_rfl

theorem authorize {q : ℝ} (E : X.Eligible i) {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q) (A : C.WithConsent (X.entry i) (X.routed i Q) p) :
    X.Authorized P i q := by
  obtain ⟨B,hb,hc⟩ := A
  refine ⟨Q,B,(add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H,?_⟩
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨hp,hf,hg⟩ := hc K b σ c s T e k I hn hdis
  refine ⟨hf,fun ht => ⟨E I hd hp ht,?_⟩⟩
  simpa only [permit,issuedType,ite_eq_right ht,grants,splitRule] using hg

include h

theorem no_partner_regular (A : C.Incidence (X.entry i) T e k)
    (hj : j ∈ X.outsideSites) (hn : j ≠ i) (hm : ¬Disjoint T (X.entry j)) :
    ¬X.ToRegular i T := by
  rintro ⟨z,e',f,r,W,he⟩
  have hz : ¬Disjoint T (X.entry z.val) :=
    not_disjoint_iff.mpr ⟨_,by rw [he]; simp,W.left⟩
  have heq := X.other_unique h A hm hn hz (fun h' => W.ne (congrArg X.entry h'))
  exact (mem_sdiff.mp hj).2 (heq.symm ▸ z.property)

include hi

omit h hi in
theorem further_outside : X.further ⊆ X.outsideSites := by
  intro i hi'
  have hn := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hi').1).1).2
  exact mem_sdiff.mpr ⟨mem_univ _, fun hh => hn (X.regular_strong hh)⟩

theorem authorize_choice (i : Fin (singleCount F)) : X.Authorized P i (X.choicePrice i) := by
  obtain ⟨A,ha,hA⟩ := X.choose_price h hi i
  refine ⟨X.noRequests,A,by rw [X.no_orders,zero_add]; exact ha,?_⟩
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨⟨j,hj,hm,hD,f,r,W⟩,hg⟩ := hA K b σ c s T e k I hd hn hdis
  have ht := X.no_partner_regular h I (X.further_outside hj) hm (X.incident_meets W)
  exact ⟨fun z e f r H => False.elim (ht ⟨z,e,f,r,H⟩),
    fun _ => ⟨⟨j,X.further_outside hj,hm,hD,f,r,W⟩,hg⟩⟩

theorem authorize_price (i : Fin (singleCount F)) : X.Authorized P i (X.routePrice i) := by
  unfold routePrice
  split
  · rename_i hh
    rcases le_total (86:ℝ) (X.choicePrice i) with hl|hl
    · rw [min_eq_left hl]
      obtain ⟨Q,p,hq,hA⟩ := X.route_ordinary h hi P hh.1
      exact X.authorize P hh.2 hq hA
    rw [min_eq_right hl]
    exact X.authorize_choice h hi P i
  exact X.authorize_choice h hi P i

end
end Tuza.ColorPlan.RegularIndex

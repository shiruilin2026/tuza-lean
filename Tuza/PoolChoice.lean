import Tuza.PoolOrdinary

/-! # Local protection and permissions for the remaining sites -/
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

variable (D : Finset (Edges V))

def Accepts (i : Fin (singleCount F)) (Q : X.Orders) (B : SplitPurchase V) : Prop :=
  ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (B b s c) →
    X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
      if X.Near D i T then b = false else X.grants i T b s)

def Contributes (i : Fin (singleCount F)) (p : ℝ) :=
  ∃ Q B, X.totalOrders P Q + (Tuza.Requests.bill B : ℝ) ≤ p ∧ X.Accepts D i Q B

def poolPrice (i : Fin (singleCount F)) :=
  min (X.directPrice i) (if C.Overlapping (X.entry i) then (667:ℝ)/8
   else if X.PoolPatterns D i ∧ X.Eligible i then 86 else 116)

theorem independent_contribution {p : ℝ} (H : X.CanPay {i} p) :
    X.Contributes P D i p := by
  obtain ⟨A,hA,ha⟩ := H
  refine ⟨X.noRequests,fun b _ c => A b c,?_,?_⟩
  · rw [X.no_orders,zero_add,split_expectation,Fintype.expect_const]
    exact ha
  intro K b σ c s T e k I hd hn hdis
  exact False.elim (hA K b σ c i (mem_singleton_self _) T e k I hd hn hdis)

theorem pool_contribution (E : X.Eligible i) (H : X.CanPool P D i) : X.Contributes P D i 86 := by
  obtain ⟨Q,p,hQ,B,hb,hc⟩ := H
  refine ⟨Q,B,(add_le_add le_rfl (Rat.cast_le.mpr hb)).trans hQ,?_⟩
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨hp,hf,hg⟩ := hc K b σ c s T e k I hn hdis
  refine ⟨hf,fun ht => ⟨E I hd hp ht,?_⟩⟩
  split
  · rename_i hx
    simpa only [poolGate,poolType,ite_eq_right ht,ite_eq_left hx,issued,allow] using hg
  rename_i hx
  simpa only [poolGate,poolType,ite_eq_right ht,ite_eq_right hx,grants,splitRule] using hg

theorem contribute_min {p q : ℝ} (hp : X.Contributes P D i p) (hq : X.Contributes P D i q) :
    X.Contributes P D i (min p q) := by
  rcases le_total p q with ht|ht
  · rwa [min_eq_left ht]
  rwa [min_eq_right ht]

include h hi in
theorem contribute_price (i : Fin (singleCount F)) : X.Contributes P D i (X.poolPrice D i) := by
  have H := X.lower_price h hi i
  unfold poolPrice
  refine X.contribute_min P D (X.independent_contribution P D H) ?_
  split
  · rename_i ha
    exact X.independent_contribution P D (X.overlapping_pay h ha)
  split
  · rename_i ha
    exact X.pool_contribution P D ha.2 (X.pool_ordinary h hi P D ha.1)
  exact X.independent_contribution P D (H.weaken (min_le_left _ _))

end
end Tuza.ColorPlan.RegularIndex

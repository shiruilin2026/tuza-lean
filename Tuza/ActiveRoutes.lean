import Tuza.MCosts
import Tuza.PoolRemainder

/-! # Eligibility restricted to actual designations (§14)
A dispensable opposite incidence is allowed if a group protects it on tails.
A long M designation on heads need only avoid the group's actual delegation
rule, even if the other single belongs to that group. -/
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
variable (D : Finset (Edges V)) (L : GroupLaw V)


def Cleared (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∀ ⦃e k⦄, C.Incidence (X.entry i) T e k → ¬ C.Dispensable (X.entry i) T →
    X.FacingDisp i T → X.Near D i T

def Delegates (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ U ∈ D, ∃ f e r, C.PriorityJoin U (X.entry i) f e r ∧ T = {f,e,r} ∧ L U f e r

def Collects (i : Fin (singleCount F)) (Q : X.Orders) (A : SplitPurchase V) :=
  ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → Disjoint T (A b s c) →
    X.fulfills i T Q b ∧ (¬ X.ToRegular i T →
      (X.AdjacentSite i T X.outsideSites ∧ X.grants i T b s ∧ ¬ X.Delegates D L i T) ∨
      (b = false ∧ ∃ U ∈ D, ∃ f r, C.Incidence U T f r))

def Assigned (i : Fin (singleCount F)) (q : ℝ) : Prop :=
  ∃ Q A, X.totalOrders P Q + (Tuza.Requests.bill A : ℝ) ≤ q ∧ X.Collects D L i Q A

def selective (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => (X.poolConsent D i Q T b s ∧ X.Cleared D i T) ∨
    (X.routed i Q T b s ∧ ¬ X.FacingDisp i T ∧ ¬ X.Delegates D L i T ∧ b = true)

/-- The P and O cancellation lemmas use equality of gates. For these two
patterns we retain the short branch only. -/
def shortConsent (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.poolConsent D i Q T b s ∧ X.Cleared D i T

def ActiveOK (i : Fin (singleCount F)) : Prop :=
  (∃ T U, C.PatternP (X.entry i) T U ∧ X.Cleared D i T ∧ X.Cleared D i U) ∨
  (∃ T, C.PatternO (X.entry i) T ∧ X.Cleared D i T) ∨
  (∃ T U W Z e r, C.PatternM (X.entry i) T U W Z e r ∧ C.AtM (X.entry i) e ∧
    ¬ X.Delegates D L i W ∧
    ((SinglePartner F (X.entry i) Z ∧ ¬ X.Delegates D L i Z) ∨
     (SinglePartner F (X.entry i) T ∧ X.Cleared D i T)))

theorem assigned_empty {p : ℝ} (A : X.Assigned P ∅ L i p) : X.Authorized P i p := by
  obtain ⟨Q,B,hb,H⟩ := A
  refine ⟨Q,B,hb,?_⟩
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hf,hq⟩ := H K b σ c s T e k I hd hn hs
  refine ⟨hf,fun ht => ?_⟩
  rcases hq ht with ⟨hA,hg,_⟩|⟨_,_,hm,_⟩
  · exact ⟨hA,hg⟩
  exact False.elim (notMem_empty _ hm)

theorem short_full (Q : X.Orders) (E : X.Cleared D i T) (H : ∀ b, X.fulfills i T Q b) :
    X.shortConsent D i Q T = issued (X.poolType D i T) (X.splitSide i T) T := by
  rw [← X.pool_full D Q H]
  funext b s
  exact propext (and_iff_left E)

include h

theorem eligible_clear (E : X.Eligible i) : X.Cleared D i T :=
  fun _ _ I hd hD => False.elim ((X.eligible_iff h).mp E I hd hD)

theorem delegate_near (H : X.Delegates D L i T) : X.Near D i T := by
  obtain ⟨U,hU,f,e,r,J,rfl,_⟩ := H
  obtain ⟨j,rfl⟩ := (X.mem U).mp J.left
  exact ⟨_,fun he => (J.common h.feasible).ne (congrArg X.entry he),
    hU,not_disjoint_iff.mpr ⟨_,by simp,J.first⟩⟩

theorem contribute_assigned {q : ℝ} (A : X.Contributes P D i q) : X.Assigned P D L i q := by
  obtain ⟨Q,B,hb,H⟩ := A
  refine ⟨Q,B,hb,?_⟩
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hf,hq⟩ := H K b σ c s T e k I hd hn hs
  refine ⟨hf,fun ht => ?_⟩
  obtain ⟨hA,hg⟩ := hq ht
  by_cases hm : X.Near D i T
  · obtain ⟨j,_,hj,_,f,r,J⟩ := hA
    exact .inr ⟨by simpa only [hm,↓reduceIte] using hg,_,(X.near_iff h D I hj J).mp hm,f,r,J⟩
  exact .inl ⟨hA,by simpa only [hm,↓reduceIte] using hg,fun hh => hm (X.delegate_near h D L hh)⟩

theorem active_payment {q : ℝ} {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q)
    (A : C.WithConsent (X.entry i) (X.selective D L i Q) p) :
    X.Assigned P D L i q := by
  obtain ⟨B,hb,hc⟩ := A
  refine ⟨Q,B,(add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H,?_⟩
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hp,hq⟩ := hc K b σ c s T e k I hn hs
  rcases hq with ⟨⟨hf,hg⟩,hE⟩|⟨⟨hf,hg⟩,hE,hL,_⟩
  · refine ⟨hf,fun ht => ?_⟩
    by_cases hm : X.Near D i T
    · obtain ⟨j,_,hj,f,r,_,_,J⟩ := X.opposite_outside h I hp ht
      refine .inr ⟨?_,_,(X.near_iff h D I hj J).mp hm,f,k,J⟩
      simpa [poolGate,poolType,ht,hm,issued,allow] using hg
    refine .inl ⟨(X.adjacent_iff h I hp ht).mpr (fun he => hm (hE I hd he)),?_,
      fun hh => hm (X.delegate_near h D L hh)⟩
    simpa [poolGate,poolType,ht,hm,grants,splitRule] using hg
  refine ⟨hf,fun ht => .inl ⟨(X.adjacent_iff h I hp ht).mpr hE,?_,hL⟩⟩
  simpa [permit,issuedType,ht,grants,splitRule] using hg

theorem short_payment {q : ℝ} {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q)
    (A : C.WithConsent (X.entry i) (X.shortConsent D i Q) p) :
    X.Assigned P D L i q := by
  obtain ⟨B,hb,hc⟩ := A
  refine X.active_payment h P D L H ⟨B,hb,?_⟩
  intro K b σ c s T e k I hn hs
  exact (hc K b σ c s T e k I hn hs).imp_right Or.inl

end
end Tuza.ColorPlan.RegularIndex

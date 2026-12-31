import Tuza.RouteConsent

/-! # Simultaneous requests and edge purchases -/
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

def FixedPay (A : Bool → (V → Bool) → Edges V) :=
  ∀ (K : C.BlockKit) b σ c, ∀ i ∈ X.outsideSites, i ∉ X.further →
    ∀ T e k, C.Incidence (X.entry i) T e k → ¬ C.Dispensable (X.entry i) T →
      ¬ K.secured b σ c T → ¬ Disjoint T (A b c)

def Sends (Q : X.Orders) (A : Bool → (V → Bool) → Edges V) :=
  ∀ (K : C.BlockKit) b σ c, ∀ i ∈ X.outsideSites, ∀ T e k,
    C.Incidence (X.entry i) T e k → ¬ C.Dispensable (X.entry i) T →
      ¬ K.secured b σ c T → Disjoint T (A b c) → X.ToRegular i T ∧ X.fulfills i T Q b

def fixedCost : ℝ :=
  116 * X.simple.card + 86 * X.groupedFans.card + 116 * X.moveSites.card

include h hi

theorem fixed_pay :
    ∃ A, X.FixedPay A ∧ (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤ X.fixedCost := by
  obtain ⟨A,ha,hp⟩ := (X.canPay_simple h hi).union (X.grouped_paid h hi)
  refine ⟨fun b c => A b c ∪ X.movePay c,?_,
    fun c _ hr hc => mem_union_right _ (X.move_buys c hr hc),?_⟩
  · intro K b σ c i hI hnot T e k I hd hn hdis
    by_cases hm : i ∈ X.moveSites
    · exact X.move_hits h hi K b σ c hm I hn (hdis.mono_right subset_union_right)
    have hu : i ∈ X.simple ∪ X.groupedFans := by
      by_cases hs : i ∈ X.strong
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,(mem_sdiff.mp hI).2⟩)
      apply mem_union_right
      by_contra hgr
      exact hnot (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hs⟩,hgr⟩,hm⟩)
    exact ha K b σ c i hu T e k I hd hn (hdis.mono_right subset_union_left)
  have hh (b) : (𝔼 c, ((A b c ∪ X.movePay c).card : ℝ)) ≤
      (𝔼 c, ((A b c).card : ℝ)) + 𝔼 c, ((X.movePay c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  unfold fixedCost
  linarith only [hp,X.move_cost,hh true,hh false]

omit hi in
theorem send_split {Q : Fin (singleCount F) → X.Orders} {B : Fin (singleCount F) → SplitPurchase V}
    {A : Bool → (V → Bool) → Edges V} (ha : X.FixedPay A)
    (H : ∀ i ∈ X.further, X.Authorizes i (Q i) (B i)) (s : Draw (ContactIndex V)) :
    X.Sends (X.combineOrders (fun i : X.further => Q i))
      (fun b c => A b c ∪ combine X.further B b s c) := by
  intro K b σ c i hi T e k I hd hn hdis
  have away (i) (hi : i ∈ X.further) : Disjoint T (B i b s c) :=
    (hdis.mono_right subset_union_right).mono_right (subset_biUnion_of_mem (fun i => B i b s c) hi)
  have inside (j) (hj : j ∈ X.outsideSites) {f r}
      (J : C.Incidence (X.entry j) T f r) (hD : ¬C.Dispensable (X.entry j) T) : j ∈ X.further := by
    by_contra hout
    exact ha K b σ c j hj hout T f r J hD hn (hdis.mono_right subset_union_left)
  have hi' := inside i hi I hd
  obtain ⟨hf,hg⟩ := H i hi' K b σ c s T e k I hd hn (away i hi')
  refine ⟨?_,X.fulfill_lift (B := fun j : X.further => Q j) ⟨i,hi'⟩ hf⟩
  by_contra ht
  obtain ⟨⟨j,hj,hm,hD,f,r,J⟩,hG⟩ := hg ht
  have hj' := inside j hj J hD
  have hg' := X.no_partner_regular h J hi (Ne.symm hm) (X.incident_meets I)
  have hb := ((H j hj' K b σ c s T f r J hD hn (away j hj')).2 hg').2
  change allow .mutual (X.splitSide j T) b (s T) at hb
  rw [X.split_opposite h I (X.incident_meets J) hm,mutual_exclusive] at hb
  exact hb hG

end
end Tuza.ColorPlan.RegularIndex

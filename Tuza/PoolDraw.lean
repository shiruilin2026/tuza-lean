import Tuza.PoolChoice

/-! # Simultaneous pricing outside a group on heads -/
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

def outsiders := X.further.filter fun i => X.entry i ∉ D

theorem pool_draw {p : Fin (singleCount F) → ℝ} (H : ∀ i ∈ (X.outsiders D), X.Contributes P D i (p i)) :
    ∃ (Q : Fin (singleCount F) → X.Orders) (B : Fin (singleCount F) → SplitPurchase V)
      (s : Draw (ContactIndex V)), (∀ i ∈ (X.outsiders D), X.Accepts D i (Q i) (B i)) ∧
    X.totalOrders P (X.combineOrders (fun i : X.outsiders D => Q i)) +
      (72 * (𝔼 c, ((combine (X.outsiders D) B true s c).card : ℝ)) +
       44 * (𝔼 c, ((combine (X.outsiders D) B false s c).card : ℝ))) ≤ ∑ i ∈ (X.outsiders D), p i := by
  unfold Contributes at H
  letI : Nonempty X.Orders := ⟨X.noRequests⟩
  choose! Q B hp ha using H
  have hh := X.combineOrders_price P (fun i : X.outsiders D => Q i)
  rw [sum_coe_sort (X.outsiders D) (fun i => X.totalOrders P (Q i))] at hh
  have hb := (Rat.cast_le (K := ℝ)).mpr (bill_combine (X.outsiders D) B)
  rw [Rat.cast_sum] at hb
  have hc := add_le_add hh hb
  rw [← sum_add_distrib] at hc
  have ht := hc.trans (sum_le_sum hp)
  rw [add_comm,← le_sub_iff_add_le,split_expectation] at ht
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty ht
  exact ⟨Q,B,s,ha,by rw [add_comm]; exact le_sub_iff_add_le.mp hs⟩

def Passes (Q : X.Orders) (A : Bool → (V → Bool) → Edges V) :=
  ∀ (K : C.BlockKit) b σ c, ∀ i ∈ X.outsideSites, X.entry i ∉ D → ∀ T e k,
    C.Incidence (X.entry i) T e k → ¬ C.Dispensable (X.entry i) T →
      ¬ K.secured b σ c T → Disjoint T (A b c) →
      (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
      (b = false ∧ ∃ U ∈ D, ∃ f r, C.Incidence U T f r)

include h

theorem near_iff (I : C.Incidence (X.entry i) T e k) (hne : j ≠ i)
    (J : C.Incidence (X.entry j) T f r) :
    X.Near D i T ↔ X.entry j ∈ D := by
  refine ⟨?_,fun hD => ⟨j,hne,hD,X.incident_meets J⟩⟩
  rintro ⟨l,hne',hl,hm⟩
  rwa [X.other_unique h I (X.incident_meets J) hne hm hne']

theorem pool_passes {Q : Fin (singleCount F) → X.Orders} {B : Fin (singleCount F) → SplitPurchase V}
    {A : Bool → (V → Bool) → Edges V} (ha : X.FixedPay A)
    (H : ∀ i ∈ X.outsiders D, X.Accepts D i (Q i) (B i)) (s : Draw (ContactIndex V)) :
    X.Passes D (X.combineOrders (fun i : X.outsiders D => Q i))
      (fun b c => A b c ∪ combine (X.outsiders D) B b s c) := by
  intro K b σ c i hi hout T e k I hd hn hdis
  have away (i) (hi : i ∈ X.outsiders D) : Disjoint T (B i b s c) :=
    (hdis.mono_right subset_union_right).mono_right (subset_biUnion_of_mem (fun i => B i b s c) hi)
  have inside (j) (hj : j ∈ X.outsideSites) (hu : X.entry j ∉ D) {f r}
      (J : C.Incidence (X.entry j) T f r) (hD : ¬C.Dispensable (X.entry j) T) :
      j ∈ X.outsiders D := by
    refine mem_filter.mpr ⟨?_,hu⟩
    by_contra hout
    exact ha K b σ c j hj hout T f r J hD hn (hdis.mono_right subset_union_left)
  have hi' := inside i hi hout I hd
  obtain ⟨hf,hg⟩ := H i hi' K b σ c s T e k I hd hn (away i hi')
  by_cases ht : X.ToRegular i T
  · exact .inl ⟨ht,X.fulfill_lift (B := fun j : X.outsiders D => Q j) ⟨i,hi'⟩ hf⟩
  obtain ⟨⟨j,hj,hm,hD,f,r,J⟩,hG⟩ := hg ht
  rw [X.near_iff h D I hm J] at hG
  by_cases hu : X.entry j ∈ D
  · rw [ite_eq_left hu] at hG
    exact .inr ⟨hG,_,hu,f,r,J⟩
  rw [ite_eq_right hu] at hG
  have hj' := inside j hj hu J hD
  have hg' := X.no_partner_regular h J hi (Ne.symm hm) (X.incident_meets I)
  have hb := ((H j hj' K b σ c s T f r J hD hn (away j hj')).2 hg').2
  rw [X.near_iff h D J (Ne.symm hm) I,ite_eq_right hout] at hb
  change allow .mutual (X.splitSide j T) b (s T) at hb
  rw [X.split_opposite h I (X.incident_meets J) hm,mutual_exclusive] at hb
  exact False.elim (hb hG)

end
end Tuza.ColorPlan.RegularIndex

import Tuza.RouteSplit

/-! # Charging a request once and fixing a common draw -/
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

theorem route_draw {p : Fin (singleCount F) → ℝ} (H : ∀ i ∈ X.further, X.Authorized P i (p i)) :
    ∃ (Q : Fin (singleCount F) → X.Orders) (B : Fin (singleCount F) → SplitPurchase V)
      (s : Draw (ContactIndex V)), (∀ i ∈ X.further, X.Authorizes i (Q i) (B i)) ∧
    X.totalOrders P (X.combineOrders (fun i : X.further => Q i)) +
      (72 * (𝔼 c, ((combine X.further B true s c).card : ℝ)) +
       44 * (𝔼 c, ((combine X.further B false s c).card : ℝ))) ≤ ∑ i ∈ X.further, p i := by
  unfold Authorized at H
  letI : Nonempty X.Orders := ⟨X.noRequests⟩
  choose! Q B hp ha using H
  have hh := X.combineOrders_price P (fun i : X.further => Q i)
  rw [sum_coe_sort X.further (fun i => X.totalOrders P (Q i))] at hh
  have hb := (Rat.cast_le (K := ℝ)).mpr (bill_combine X.further B)
  rw [Rat.cast_sum] at hb
  have hc := add_le_add hh hb
  rw [← sum_add_distrib] at hc
  have ht := hc.trans (sum_le_sum hp)
  rw [add_comm,← le_sub_iff_add_le,split_expectation] at ht
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty ht
  exact ⟨Q,B,s,ha,by rw [add_comm]; exact le_sub_iff_add_le.mp hs⟩

include h hi

theorem route_bill {p : Fin (singleCount F) → ℝ} (H : ∀ i ∈ X.further, X.Authorized P i (p i)) :
    ∃ Q A, X.Sends Q A ∧ (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) +
      X.totalOrders P Q ≤ X.fixedCost + ∑ i ∈ X.further, p i := by
  obtain ⟨A,ha,hr,hp⟩ := X.fixed_pay h hi
  obtain ⟨Q,B,s,hB,hq⟩ := X.route_draw P H
  refine ⟨_,_,X.send_split h ha hB s,fun c r h hr' => mem_union_left _ (hr c r h hr'),?_⟩
  have hh (b) : (𝔼 c, ((A b c ∪ combine X.further B b s c).card : ℝ)) ≤
      (𝔼 c, ((A b c).card : ℝ)) + 𝔼 c, ((combine X.further B b s c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  linarith only [hp,hq,hh true,hh false]

theorem send_rest (K : C.BlockKit) {Q : X.Orders} {A} (H : X.Sends Q A) :
    X.Remainder K Q (fun _ _ _ => A) := by
  constructor
  · intro w π σ b c T ht hc hm hn hdis
    obtain ⟨S,hS,hit,hd⟩ := (ColorPlan.structural h hi).kept ht hc
    obtain ⟨e,k,I⟩ := at_single h.feasible ht hc hS hit
    obtain ⟨i,rfl⟩ := (X.mem _).mp hS
    have hu : i ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hi' => hn ⟨i,hi'⟩ _ _ I⟩
    obtain ⟨⟨z,a,f,r,W,he⟩,_⟩ := H K b σ c i hu T e k I hd hm hdis
    have hz : ¬Disjoint T (X.single z) := not_disjoint_iff.mpr ⟨_,by rw [he]; simp,W.left⟩
    obtain ⟨g,d,J⟩ := at_single h.feasible ht hc W.first hz
    exact hn z g d J
  · intro w π σ b c s _ U e f r W hn he hf hnone hr hdis
    obtain ⟨j,rfl⟩ := (X.mem _).mp W.second
    have hu : j ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hj => hn ⟨j,hj⟩ rfl⟩
    obtain ⟨R,hs⟩ := (X.site s).exists_regular h hi
    have hw : ¬Disjoint ({e,f,r} : Edges V) (X.single s) :=
      not_disjoint_iff.mpr ⟨e,by simp,W.left⟩
    have hg := C.guard h hi hs W.second W.ne hw
    obtain ⟨a,k,D⟩ := at_single h.feasible W.triad (W.contact h.feasible)
      W.second (not_disjoint_iff.mpr ⟨f,by simp,W.right⟩)
    exact hnone ((H K b σ c j hu _ a k D hg (active_not_paid h K W he hf hr)
      hdis).2 s e f r ⟨W,rfl⟩ w)

end
end Tuza.ColorPlan.RegularIndex

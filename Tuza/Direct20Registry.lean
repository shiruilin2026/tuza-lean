import Tuza.Direct22Registry
import Tuza.Direct20WireBudget

/-! ## §22. Adding the prices of the remaining singles

The row orders and the orders placed at common contacts are combined
once. Summing the local and contact accounts cancels each signed move,
including any receipts for unused priority requests. A K prepayment
made by more than one row is charged only once. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups


namespace Registry
variable {L : Groups X} {O : L.other → Omission V} {q : L.other → ℝ}
    {M : L.other → X.Orders} {Q : Edges V → X.Orders}
    {N : Edges V → Tuza.Requests.Neighbor}
    {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

theorem left_fulfills (a : L.other) (H : X.fulfills i T (M a) b) :
    X.fulfills i T (combine (L := L) X M Q) b :=
  X.fulfill_lift (B := fun u : Bool => if u then X.combineOrders M else X.combineOrders Q)
    true (X.fulfill_lift (B := M) a H)

theorem right_fulfills (H : X.fulfills i T (Q T) b) :
    X.fulfills i T (combine (L := L) X M Q) b :=
  X.fulfill_lift (B := fun u : Bool => if u then X.combineOrders M else X.combineOrders Q)
    false (X.fulfill_lift (B := Q) T H)

theorem combine_price (P : X.Plans) :
    X.totalOrders P (combine (L := L) X M Q) ≤
      (∑ a, X.totalOrders P (M a)) + ∑ T, X.totalOrders P (Q T) :=
  (Draft14.merge_cost X P _ _).trans (add_le_add
    (X.combineOrders_price P M) (X.combineOrders_price P Q))

theorem base_price (R : Registry L) (W₀ : Wire X) (μ : L.other → Moves V)
    (hp : W₀.pre = R.pre W₀ μ) :
    W₀.base ≤ ∑ a, prepCost W₀ ((R.row a).list W₀ (μ a)) := by
  let V₀ (S : Edges V) : ℝ := C.priceK S (W₀.L.long S) (W₀.L.short S)
  let U (a : L.other) := (R.row a).list W₀ (μ a)
  have hv (S : Edges V) : 0 ≤ V₀ S := by unfold V₀ priceK; split <;> norm_num
  have hsum (a : L.other) :
      prepCost W₀ (U a) = ∑ S, if S ∈ U a then V₀ S else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,prepCost,Rat.cast_sum]
  change W₀.base ≤ ∑ a, prepCost W₀ (U a)
  simp only [hsum]
  rw [sum_comm]
  have hn (S : Edges V) (a : L.other) : 0 ≤ if S ∈ U a then V₀ S else 0 := by
    split
    · exact hv S
    exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X.shortMembers)
    (fun S _ _ => sum_nonneg fun a _ => hn S a))
  unfold Wire.base
  apply sum_le_sum
  intro S _
  split
  case isFalse => exact sum_nonneg fun a _ => hn S a
  rename_i hm
  rw [hp,pre] at hm
  obtain ⟨a,ha,hS⟩ := mem_biUnion.mp hm
  have hle := single_le_sum (fun a _ => hn S a) ha
  rw [ite_eq_left (show S ∈ U a from hS)] at hle
  exact hle

theorem balance (h : IsOptimal (triangles G) F) (P : X.Plans)
    (R : Registry L) (W₀ : Wire X) (μ : L.other → Moves V)
    (hb : ∀ T, R.massBound W₀ μ h N P Q T) :
    (∑ T, X.totalOrders P (Q T)) + (∑ T ∈ R.calls, W₀.charge h T) ≤
      (∑ a, movesCost (μ a)) + L.credit N := by
  have hfee : (∑ T, volume (L := L) μ T) = ∑ a, movesCost (μ a) := by
    simp only [volume,movesCost,Rat.cast_sum]
    rw [sum_comm]
  have hh := sum_le_sum (s := univ) fun T _ => hb T
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,hfee] at hh
  rw [L.credit_eq N h,Rat.cast_sum]
  exact hh

theorem budget (h : IsOptimal (triangles G) F) (P : X.Plans)
    (R : Registry L) (W₀ : Wire X) (μ : L.other → Moves V)
    (hu : W₀.U = R.calls) (hp : W₀.pre = R.pre W₀ μ)
    (hc : ∀ a, Local (R.row a) h K P W₀ R.paired (μ a) v₀ long (O a) (q a) (M a))
    (hb : ∀ T, R.massBound W₀ μ h N P Q T) :
    (∑ a, q a) + X.totalOrders P (combine (L := L) X M Q) + (W₀.policy h).price ≤
      86 * L.other.card + L.credit N := by
  have hrows := sum_le_sum (s := univ) fun a _ => (hc a).cost
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hrows
  have hprice := W₀.combined h
  rw [hu] at hprice
  linarith only [hrows,hprice,base_price R W₀ μ hp,balance h P R W₀ μ hb,
    combine_price (M := M) (Q := Q) (L := L) P]

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

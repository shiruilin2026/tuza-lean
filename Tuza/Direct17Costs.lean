import Tuza.Direct17Lists

/-! ## §17. Assembling the long and short designations in one row -/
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
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

open Direct17 (special unserved limit works)
namespace SharedRow
variable {q₀ : ℚ} {D₁ : Finset (Edges V)} {μ : Moves V}

variable (B : List X i f t q₀ D₁) (hm : B.ok μ)
def both (C : ColorPlan G F) (f t : Sym2 V) (D₁ : Finset (Edges V)) :=
  special C f t ∪ D₁
def charge (X : C.RegularIndex) (i : Fin (singleCount F)) (f t : Sym2 V)
    (D₁ : Finset (Edges V)) (q₀ : ℚ) (μ : Moves V) :=
  limit C f t (inbox C f t μ) (net X i D₁ q₀ μ) -
    ((∑ T ∈ D₁, net X i D₁ q₀ μ T : ℚ) : ℝ)

include B
theorem orders (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans) :
    ∃ Q : X.Orders, X.totalOrders P Q ≤ ((∑ T ∈ both C f t D₁, fee X i D₁ q₀ T : ℚ) : ℝ) ∧
      ∀ T ∈ both C f t D₁, X.fulfills i T Q true := by
  have hx (T : ↥(both C f t D₁)) : ∃ Q : X.Orders,
      X.totalOrders P Q ≤ (fee X i D₁ q₀ T : ℝ) ∧ X.fulfills i T Q true := by
    by_cases ht : T.val ∈ D₁
    · obtain ⟨Q,hq,hQ⟩ := X.designation_order h hi P i T false
      exact ⟨Q,by simpa [fee,ht] using hq,hQ true (.inr rfl)⟩
    have hr := (mem_union.mp T.property).resolve_right ht
    rw [fee,ite_eq_right ht]
    exact exceptional_order h hi P (B.exceptional _ hr) hr
  choose Q hq hQ using hx
  refine ⟨X.combineOrders Q, (X.combineOrders_price P Q).trans ?_,?_⟩
  · rw [←sum_attach (both C f t D₁) (fee X i D₁ q₀),Rat.cast_sum]
    exact sum_le_sum fun T _ => hq T
  intro T ht
  exact X.fulfill_lift (B := Q) ⟨T,ht⟩ (hQ ⟨T,ht⟩)

include hm
theorem received_bound :
    movesCost μ ≤ ((∑ T ∈ both C f t D₁, (μ T).fee : ℚ) : ℝ) -
      39/4 * (inbox C f t μ).card := by
  have hd : Disjoint (both C f t D₁) (inbox C f t μ) := by
    refine disjoint_left.mpr fun T ht hi' => ?_
    obtain ⟨hl,hs⟩ := mem_sdiff.mp (mem_filter.mp hi').1
    exact (mem_union.mp ht).elim hs (disjoint_left.mp B.separate hl)
  have hz : (∑ T, (μ T).fee) = (∑ T ∈ both C f t D₁ ∪ inbox C f t μ, (μ T).fee) := by
    symm
    apply sum_subset (subset_univ _)
    intro T _ hn
    simp only [mem_union,both,inbox,mem_filter,mem_sdiff] at hn
    have hs : T ∉ special C f t := by tauto
    have ht : T ∉ D₁ := by tauto
    by_cases hl : T ∈ C.basicTriangles f
    · have hr : ¬ (μ T).fee < 0 := by tauto
      exact ((accepts B hm hl hs).resolve_left (by linarith)).1
    simpa only [List.row,dite_eq_right hs,dite_eq_right ht,dite_eq_right hl,Port.legal] using hm T
  have hi : (∑ T ∈ inbox C f t μ, (μ T).fee) ≤
      ∑ _T ∈ inbox C f t μ, -(39/4 : ℚ) := by
    apply sum_le_sum
    intro T ht
    obtain ⟨hh,hf⟩ := mem_filter.mp ht
    obtain ⟨hl,hs⟩ := mem_sdiff.mp hh
    exact (accepts B hm hl hs).resolve_right (fun hh => hf.ne hh.1)
  rw [sum_const,nsmul_eq_mul] at hi
  rw [movesCost,hz,sum_union hd,Rat.cast_add]
  have hp := (Rat.cast_le (K := ℝ)).mpr hi
  push_cast at hp ⊢
  linarith only [hp]

end SharedRow
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

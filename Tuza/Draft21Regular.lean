import Tuza.Draft21Duties

/-! §21. The heads order to a regular endpoint is paid from the
same quote. No cost of a regular endpoint is charged a second time.
Any remaining credit is available for nonregular requests. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


theorem minimum (o : Offer) : 6 ≤ o.price := by cases o <;> decide +kernel

include h hi in
theorem not_regular (ho : B ⊆ X.outsideSites) (ht : T ∈ (A.row i).requests)
    (hop : Opposite (X := X) i T) : ¬X.ToRegular i T := by
  rintro ⟨z,e,p,r,J⟩
  obtain ⟨_,_,I⟩ := A.incidence h hi ht
  obtain ⟨j,hne,hj⟩ := hop
  have hz : z.val ≠ i.val := fun he => J.1.ne (congrArg X.entry he)
  have hm : ¬Disjoint T (X.entry z.val) :=
    not_disjoint_iff.mpr ⟨e,by rw [J.2]; simp,J.1.left⟩
  have he := X.other_unique h I hj (different hne) hm hz
  exact (mem_sdiff.mp (ho j.property)).2 (he.symm ▸ z.property)

namespace Permissions
variable {A} (P : A.Permissions)

def route (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (ho : B ⊆ X.outsideSites) : A.Permissions where
  gate := fun i T => if X.ToRegular i T then noneAllowed _ else P.gate i T
  budget := by
    intro i T ht
    split
    · rw [units_none,zero_mul]
      exact (by norm_num : (0:ℚ) ≤ 6).trans (minimum _)
    exact P.budget i T ht
  coordinate := by
    intro i T ht hop
    rw [ite_eq_right (A.not_regular h hi ho ht hop)]
    exact P.coordinate i T ht hop
  heads := by
    intro i T s
    split
    · exact id
    exact P.heads i T s

def costOrders (i : B) : ℚ :=
  ∑ j : (A.row i).requests, X.designationFee i j false

def credit (i : B) : ℚ := P.unused i - costOrders (A := A) i

include h hi in
theorem route_credit (ho : B ⊆ X.outsideSites) (i : B) :
    0 ≤ (P.route h hi ho).credit i := by
  rw [credit,unused,costOrders,←sum_sub_distrib]
  refine sum_nonneg fun j _ => ?_
  by_cases hh : X.ToRegular i j
  · norm_num [route,designationFee,hh,units_none]
    linarith only [minimum (A.row i).offer]
  simp only [route,designationFee,hh,↓reduceIte]
  linarith only [P.budget _ _ j.property]

variable (L : X.Plans)

include h hi in
theorem orders (A : X.DraftFamily K B) :
    ∃ Q : X.Orders, X.totalOrders L Q ≤ ∑ i : B, (costOrders (A := A) i : ℝ) ∧
      ∀ i : B, ∀ T ∈ (A.row i).requests, X.fulfills i T Q true := by
  choose q hq hQ using fun (i : B) (t : (A.row i).requests) =>
    X.designation_order h hi L i t false
  let Q (i : B) := X.combineOrders (q i)
  refine ⟨X.combineOrders Q,(X.combineOrders_price L Q).trans ?_,?_⟩
  · refine sum_le_sum fun i _ => (X.combineOrders_price L (q i)).trans ?_
    rw [costOrders,Rat.cast_sum]
    exact sum_le_sum fun t _ => hq i t
  intro i T ht
  exact X.fulfill_lift (B := Q) i (X.fulfill_lift (B := q i) ⟨T,ht⟩
    (hQ i ⟨T,ht⟩ true (.inr rfl)))

variable {J : Type*} [Fintype J] {D : C.TicketSheet J}

include h hi in
theorem regular (ho : B ⊆ X.outsideSites) (H : A.Registered D) (U : D.Reserve) :
    ∃ (Q : X.Orders), ∃ Y u, (P.route h hi ho).Settled D U Y u ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders L Q + (↑A.Fee : ℝ) +
        (∑ i, ((P.route h hi ho).credit i : ℝ)) ≤ 86 * B.card ∧
      ∀ i : B, ∀ T ∈ (A.row i).requests, X.fulfills i T Q true := by
  obtain ⟨Q,hq,hQ⟩ := orders h hi L A
  obtain ⟨Y,u,hs⟩ := (P.route h hi ho).settle h hi H U
  refine ⟨Q,Y,u,hs,?_,hQ⟩
  simp only [credit,Rat.cast_sub,sum_sub_distrib]
  linarith only [hs.net,hq]

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex

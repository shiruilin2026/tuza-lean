import Tuza.Direct16Home
import Tuza.MultipleSmall

/-! ## §16. Sites with no incoming payments and a single opposite the short demand -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


variable {I : Finset (Edges V)}

include h hi
theorem counts16 :
    A.x16 ≤ A.y16 ∧ A.y16 ≤ (C.baseTriangles A.short).card :=
  A.sizes.counts h hi

theorem lightCore16 (hs : A.single16) (Q : X.Orders)
    (hp : 165/4 + X.totalOrders P Q + ((A.x16:ℝ) + A.y16) * (27/4) +
      (A.reserve16 : ℝ) ≤ 86)
    (hc : ∀ T ∈ A.localContacts, T ∈ A.ask16 ∨ T ∈ A.receive16 ∧ X.fulfills i T Q true) :
    Nonempty (A.Core16 K P ∅) := by
  have ht : C.Lights (X.entry i) (C.sideList A.long A.short) (C.sideCount A.long A.short) := by
    unfold single16 at hs
    rw [A.atSite] at hs ⊢
    exact A.sizes.light_set h hs
  obtain ⟨R,_,hr,hq,hu⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  refine A.make16 h hi K P ∅ R hr Q (fun _ => ∅) (.const _) (by simp) ?_ ?_
  · have hh : R.fee ≤ ((A.x16:ℚ) + A.y16) * (27/4) := by
      rw [hq]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      have hh := ht.2
      rw [sideCount,card_exteriorOptions (X.entry_single i) (A.arms h).1,
        card_exteriorOptions (X.entry_single i) (A.arms h).2.1] at hh
      exact hh
    have hh' := (Rat.cast_le (K := ℝ)).mpr hh
    have hh'' := (Rat.cast_le (K := ℝ)).mpr A.tails_cap16
    norm_num [billed16] at hh' hh'' ⊢
    linarith only [hh',hh'',hp]
  intro σ c T e k J hn _
  have hh := (J.at_outer h.feasible hn).1
  have hb (ht : T ∈ A.localContacts) : T ∉ (∅ : Finset _) ∧
      (T ∈ A.ask16 ∨ T ∈ A.receive16 ∧ (X.ToRegular i T → X.fulfills i T Q true)) :=
    ⟨notMem_empty _,(hc T ht).imp_right fun H => ⟨H.1,fun _ => H.2⟩⟩
  rcases A.side16 J with rfl|rfl
  · rcases hh with hh|hh
    · exact .inr (hb (mem_union_right _ (J.basic hh)))
    exact .inl (hu K σ c _ (mem_union_right _ (J.option hh)) hn)
  rcases hh with hh|hh
  · exact .inr (hb (mem_union_left _ (J.basic hh)))
  exact .inl (hu K σ c _ (mem_union_left _ (J.option hh)) hn)

theorem lowPrice16 (hl : A.Low) (hs : A.single16) :
    165/4 + ((A.x16:ℚ) + A.y16) * (27/4) + A.reserve16 ≤ 86 := by
  have hx : A.x16 ≤ 1 := Nat.le_of_lt_succ (not_le.mp hl.2)
  have hy : A.y16 ≤ 2 := Nat.le_of_lt_succ (not_le.mp hl.1)
  have hxy := (A.counts16 h hi).1
  by_cases hj : A.joint16
  · rw [reserve16,ite_eq_left hj,hj.1,hj.2]
    norm_num
  have hsum : A.x16 + A.y16 ≤ 2 := by unfold joint16 at hj; omega
  have hA : A.ask16 = C.basicTriangles A.long ∪ C.basicTriangles A.short := by
    simp [ask16,hl.1,hl.2,hs,localContacts,basicDuo]
  let L : ℚ := if A.x16 + A.y16 ≤ 1 then 12 else if A.y16 = 2 then 9 else 43/4
  let S : ℚ := if A.x16 + A.y16 ≤ 1 then 12 else if A.x16 = 0 then 12 else 9
  have hL : ∑ T ∈ C.basicTriangles A.long, A.limit16 T = 2 * L := by
    have he (T) (ht : T ∈ C.basicTriangles A.long) : A.limit16 T = L := by
      simp [limit16,hs,disjoint_left.mp (A.sides_disjoint h) ht,L]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,
      (show (C.basicTriangles A.long).card = 2 from A.sizes.two)]
    norm_num
  have hS : ∑ T ∈ C.basicTriangles A.short, A.limit16 T = S := by
    have he (T) (ht : T ∈ C.basicTriangles A.short) : A.limit16 T = S := by
      simp [limit16,hs,ht,S]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,
      (show (C.basicTriangles A.short).card = 1 from A.sizes.short)]
    norm_num
  rw [reserve16,ite_eq_right hj,hA,sum_union (A.sides_disjoint h),hL,hS]
  have hp := Credits.small_price _ _ hxy hsum
  have hh : 2 * L + S = Credits.smallCharge A.x16 A.y16 := by
    unfold L S Credits.smallCharge
    split_ifs <;> first | norm_num1; done | omega
  rw [hh]
  linarith only [hp]

theorem low16 (hl : A.Low) (hs : A.single16) (hi' : I ⊆ A.receive16) :
    Nonempty (A.Core16 K P I) := by
  have he : I = ∅ := subset_empty.mp (by simpa [receive16,hl.1,hl.2,hs] using hi' : I ⊆ ∅)
  subst I
  refine A.lightCore16 h hi K P hs X.noRequests ?_ ?_
  · rw [X.no_orders,add_zero]
    have hp := (Rat.cast_le (K := ℝ)).mpr (A.lowPrice16 h hi hl hs)
    push_cast at hp
    exact hp
  intro T ht
  exact .inl (by simpa [ask16,hl.1,hl.2,hs] using ht)


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan

import Tuza.LocalPoolChoice

/-! # Selecting one common draw for all remaining sites

The draw is chosen against the sum of the charges before overlapping
purchases are identified. This preserves the support bound at the
same price. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)} {L M : GroupLaw V}

variable (D)
include h hi

def fixedTerms : ℝ :=
  2 * X.simple.card + 3 * X.groupedFans.card + 2 * X.moveSites.card

theorem pool_bill_local {p : Fin (singleCount F) → ℝ}
    (H : ∀ i ∈ X.outsiders D, X.LocalContributes P D i (p i) d n) :
    ∃ Q A v, X.Passes D Q A ∧
      (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
      Cut.Counts (max 7 d) (X.fixedTerms + (X.outsiders D).card * n) (A true) v ∧
      72 * (𝔼 c, v c) + 44 * (𝔼 c, ((A false c).card : ℝ)) +
        X.totalOrders P Q ≤ X.fixedCost + ∑ i ∈ X.outsiders D, p i := by
  classical
  obtain ⟨A, u, ha, hr, hl, hp⟩ := X.fixed_items h hi
  unfold LocalContributes at H
  let _ : Nonempty X.Orders := ⟨X.noRequests⟩
  choose! Q B v hb hA hloc using H
  let R := X.combineOrders (fun i : X.outsiders D => Q i)
  have hh := X.combineOrders_price P (fun i : X.outsiders D => Q i)
  rw [sum_coe_sort (X.outsiders D) (fun i => X.totalOrders P (Q i))] at hh
  have hq : (𝔼 s, ∑ i ∈ X.outsiders D, (72 * (𝔼 c, v i s c) +
      44 * 𝔼 c, ((B i false s c).card : ℝ))) ≤
      (∑ i ∈ X.outsiders D, p i) - X.totalOrders P R := by
    rw [expect_sum_comm, le_sub_iff_add_le']
    refine (add_le_add hh le_rfl).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum hb
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty hq
  have hu := hl.union (Cut.Counts.list (X.outsiders D) (fun i => B i true s)
    (fun i => v i s) (fun i hi => hloc i hi s))
  refine ⟨_, _, _, X.pool_passes h D ha hA s, fun c _ he hc => mem_union_left _ (hr c _ he hc),
    hu, ?_⟩
  have ht : (𝔼 c, ((A false c ∪ combine (X.outsiders D) B false s c).card : ℝ)) ≤
      (𝔼 c, ((A false c).card : ℝ)) +
      (𝔼 c, ∑ i ∈ X.outsiders D, ((B i false s c).card : ℝ)) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← Nat.cast_sum]
    have hc : (combine (X.outsiders D) B false s c).card ≤
        ∑ i ∈ X.outsiders D, (B i false s c).card := card_biUnion_le
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left hc (A false c).card)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← expect_sum_comm, ← expect_sum_comm] at hs
  rw [expect_add_distrib]
  unfold R at hs
  linarith only [hs, ht, hp]

end
end Tuza.ColorPlan.RegularIndex

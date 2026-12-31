import Tuza.LocalTeamTerms
import Tuza.PageBudget

/-! # Bounded payments for a fixed draw of a team and its outside sites -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (D : Finset (Edges V)) (K : C.BlockKit)
variable {E : Finset (Edges V)} (L : GroupLaw V)

/-- Both applications of the split draw use the same sum of charges.
The heads count can be a sum even for a single site. -/
def LocalOnBill (P : X.Plans) (D : Finset (Edges V)) (L : GroupLaw V) (i : Fin (singleCount F))
    (p : ℝ) (d : ℕ) (n : ℝ) :=
  ∃ (Q : X.Orders) (B : SplitPurchase V) (u : Draw (ContactIndex V) → (V → Bool) → ℝ),
    X.totalOrders P Q + (𝔼 s, (72 * (𝔼 c, u s c) +
      44 * (𝔼 c, ((B false s c).card : ℝ)))) ≤ p ∧
    X.OnDraw D L i Q B ∧ ∀ s, Cut.Counts d n (B true s) (u s)

namespace LocalOnBill
variable {X P D L}

theorem plain (H : X.LocalOnBill P D L i p d n) : X.OnBill P D L i p := by
  obtain ⟨Q, B, u, hp, ha, hl⟩ := H
  refine ⟨_, _, le_trans ?_ hp, ha⟩
  rw [split_expectation]
  exact add_le_add le_rfl (expect_le_expect fun s _ =>
    add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ => (hl s).upper c)
      (by norm_num)) le_rfl)

theorem relax (H : X.LocalOnBill P D L i p d n) (hp : p ≤ q) (hd : d ≤ a) (hn : n ≤ m) :
    X.LocalOnBill P D L i q a m := by
  obtain ⟨Q, B, u, hb, ha, hl⟩ := H
  exact ⟨Q, B, u, hb.trans hp, ha, fun s => (hl s).relax hd hn⟩

theorem of_size {B : SplitPurchase V} {Q : X.Orders}
    (hp : X.totalOrders P Q + (Tuza.Requests.bill B : ℝ) ≤ p)
    (ha : X.OnDraw D L i Q B) (hl : ∀ s, Cut.Reads d (fun c => (B true s c).card)) :
    X.LocalOnBill P D L i p d 1 :=
  ⟨Q, B, fun s c => (B true s c).card, by rwa [← split_expectation], ha,
    fun s => Cut.Counts.of_size (hl s)⟩


end LocalOnBill

theorem on_draw_local (H : X.LocalContributes P D i p d n) :
    X.LocalOnBill P D L i p d n := by
  obtain ⟨Q, B, u, hp, ha, hl⟩ := H
  refine ⟨Q, B, u, hp, ?_, hl⟩
  intro K b σ c s T e k I hd hn hs
  obtain ⟨hf, hq⟩ := ha K b σ c s T e k I hd hn hs
  refine ⟨hf, fun ht => ⟨(hq ht).1, ?_⟩⟩
  have hg := (hq ht).2
  split at hg <;> simp_all only [↓reduceIte, true_or]

include h hi

theorem draw_bill_local {p : Fin (singleCount F) → ℝ}
    (H : ∀ i ∈ X.outsiders D, X.LocalOnBill P D L i (p i) d n) :
    ∃ Q A v, X.DrawKept D L Q A ∧
      (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
      Cut.Counts (max 7 d) (X.fixedTeamTerms + (X.outsiders D).card * n) (A true) v ∧
      72 * (𝔼 c, v c) + 44 * (𝔼 c, ((A false c).card : ℝ)) +
        X.totalOrders P Q ≤ X.fixedCost + ∑ i ∈ X.outsiders D, p i := by
  classical
  obtain ⟨A, u, ha, hr, hl, hp⟩ := X.fixed_team_items h hi
  unfold LocalOnBill at H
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
  refine ⟨_, _, _, X.pass_draw h D L ha hA s, fun c _ he hc => mem_union_left _ (hr c _ he hc),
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

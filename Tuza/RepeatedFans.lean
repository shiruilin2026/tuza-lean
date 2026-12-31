import Tuza.SitePayment

/-! # Repeated paired reds at fans (§14)

Charge the red once over the group and take all crossing long edges.
For two fans only the four possible tips can trigger the common charge.
For a larger group the red is taken whenever it is noncrossing.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {U : Finset (Fin (singleCount F))} {p : ℝ}
include h hi

theorem repeated_fans (L : Fin (singleCount F) → Sym2 V)
    (H : ∀ i ∈ U, C.FanWitness (X.entry i) (L i) r) (hn : 2 ≤ U.card) :
    X.CanPay U (86 * U.card) := by
  let Y := U.image L
  let A := Cut.endpoints Y
  let wide := decide (3 ≤ U.card)
  let pay (c : V → Bool) := Cut.select G c Y false ∪ Cut.redPayment r A wide c
  have hits (i) (hu : i ∈ U) : (L i).toFinset ⊆ A :=
    subset_biUnion_of_mem Sym2.toFinset (mem_image_of_mem L hu)
  refine ⟨fun _ => pay,?_,?_⟩
  · intro K b σ c i hu T e k I _ hm hd
    have D := (H i hu).protection h hi I hm (hits i hu) wide
    apply D (hd.mono_right (union_subset_union _ (Subset.refl _)))
    intro z hz
    obtain ⟨hs,hx⟩ := mem_filter.mp hz
    obtain ⟨hs,hg⟩ := Cut.mem_prune.mp hs
    obtain rfl := mem_singleton.mp hs
    exact paid_mem hg (mem_image_of_mem L hu) hx
  obtain ⟨i,hu⟩ := card_pos.mp (by omega : 0 < U.card)
  have he := (H i hu).red_actual.1
  have ha : ∀ p ∈ r, p ∉ A := by
    intro p hp hm
    obtain ⟨f,hf,hp'⟩ := mem_biUnion.mp hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact (H j hj).red_actual.2 p hp (mem_toFinset.mp hp')
  have hY : Y.card ≤ U.card := card_image_le
  have hA : A.card ≤ 2 * U.card :=
    (Cut.endpoints_card Y).trans (Nat.mul_le_mul_left _ hY)
  have hr : 116 * (𝔼 c, ((Cut.redPayment r A wide c).card : ℚ)) ≤ 28 * U.card :=
    Cut.red_group he ha hn hA
  have hu : (𝔼 c, ((pay c).card : ℚ)) ≤ (𝔼 c, ((Cut.select G c Y false).card : ℚ)) +
      𝔼 c, ((Cut.redPayment r A wide c).card : ℚ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun _ _ => by unfold pay; exact_mod_cast card_union_le _ _
  have hb := (paid_select G Y false).mono hY
  unfold Paid at hb
  have hz : 116 * (𝔼 c, ((pay c).card : ℚ)) ≤ 86 * U.card := by linarith
  have hz' := (Rat.cast_le (K := ℝ)).mpr hz
  simp only [Fintype.expect_eq_sum_div_card] at hz' ⊢
  push_cast at hz'
  linarith only [hz']

end
end Tuza.ColorPlan.RegularIndex

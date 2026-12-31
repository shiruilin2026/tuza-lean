import Tuza.Draft14Join

/-! # §22. Adding the charges for the first classes of singles -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (U : Supply F)


include h hi in
theorem finish {Q : X.Orders} {Z : C.MarkBuy} {z : C.MarkTally} {d : ℕ} {L : ℝ}
    {pass} (ha : X.Complementary22 K Q Z pass)
    (hl : C.MarkBound Z z d (L * packingNumber G))
    (hb : C.tallyWeight z + X.totalOrders P Q ≤
      (∑ i ∈ X.further, X.share22 i) + 14 * C.release.card) :
    ∃ B : X.Balanced K P,
      Cut.IntegerBill (max 17 d) ((5+L) * packingNumber G)
        (fun x => B.rule.count true (Cut.color x)) := by
  obtain ⟨Y,u,hu,hR,hm,hloc,hcost⟩ :=
    X.outside22 h hi K P ha hl
  have hh : X.totalCharge P u + X.totalOrders P Q ≤ X.allowance := by
    linarith only [X.allocated22 h hi,hcost,hb]
  obtain ⟨w,π,σ,B,hB⟩ := X.settle_items h hi K P Q hu hR hm hh
  refine ⟨B,?_⟩
  rw [hB]
  have ht := X.itemized_local h hi K _ hu hR hloc w π σ
  rw [← max_assoc,show max 17 7 = 17 by decide,← add_mul,
    show (2:ℝ)+(3+L) = 5+L by ring] at ht
  exact ht

include h in
theorem capacity :
    ((X.further \ X.unsettled).card : ℝ) + (family X).card ≤ packingNumber G := by
  have ha := card_le_card (subset X)
  have hb := NormalBlocks.group_capacity C
  have hc : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have he := card_le_univ X.further
  rw [Fintype.card_fin] at he
  have hf := card_le_card (unpaid X)
  rw [card_sdiff_of_subset (unpaid X)]
  exact_mod_cast (show X.further.card - X.unsettled.card + (family X).card ≤
      packingNumber G by omega)

theorem remaining_budget :
    (∑ i ∈ X.further \ X.unsettled, X.share22 i) +
      86 * (family X).card + 86 * (rest X).card = ∑ i ∈ X.further, X.share22 i := by
  have hh (i) (hm : i ∈ X.unsettled) : X.share22 i = 86 := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hm
    simp [share22,extra22,ha,hb]
  have hs := sum_sdiff (f := X.share22) (unpaid X)
  rw [sum_congr (s₁ := X.unsettled) rfl hh,sum_const,nsmul_eq_mul] at hs
  have he : ((rest X).card : ℝ) + (family X).card = X.unsettled.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (subset X)
  linarith only [he,hs]

variable {d : ℕ} {L : ℝ}

include h hi in
theorem balance (hu : Sufficient X (family X) U)
    (R : Coin V → X.Orders) (B : Coin V → C.MarkBuy) (z : Coin V → C.MarkTally)
    (hb : ∀ s, Later X K U s (R s) (B s))
    (hz : ∀ s, C.MarkBound (B s) (z s) d (L * packingNumber G))
    (hp : (𝔼 s, (C.tallyWeight (z s) + X.totalOrders P (R s))) ≤
      86 * (rest X).card + 14 * C.release.card) :
    ∃ A : X.Balanced K P,
      Cut.IntegerBill (max 17 d) ((6+L) * packingNumber G)
        (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨Q,Y,u,hy,hp',hd⟩ := joint X h hi P (family X) U hu
    ((subset X).trans ((unpaid X).trans X.further_outside)) (fun _ hm => (mem_filter.mp hm).2)
  obtain ⟨A,a,ha,hac,han⟩ := retained X h hi K
  have hx : (𝔼 s, (C.tallyWeight (u s) + (C.tallyWeight (z s) + X.totalOrders P (R s)))) ≤
      86 * (family X).card + 86 * (rest X).card + 14 * C.release.card - X.totalOrders P Q := by
    rw [expect_add_distrib]
    linarith only [hp,hp']
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hx
  have he : ((X.further \ X.unsettled).card : ℝ) + (family X).card + L * packingNumber G ≤
      (1 + L) * packingNumber G := by
    rw [add_mul,one_mul]
    exact add_le_add (capacity X h) le_rfl
  have ht := finish X h hi K P (common X h hi K U hd han (hb s))
    (((ha.union (hy s)).union (hz s)).relax le_rfl he) (by
      rw [tally_add,tally_add]
      linarith only [hs,remaining_budget X,hac,merge_cost X P Q (R s)])
  rw [← max_assoc, show max 17 (max 4 12) = 17 by decide,
    show (5:ℝ)+(1+L) = 6+L by ring] at ht
  exact ht

end Draft14
end
end Tuza.ColorPlan.RegularIndex

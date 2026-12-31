import Tuza.Draft20Late

/-! # §22. Adding the ordinary, priority and remaining purchases

The last rows may register individual tickets for use on either branch.
All rows are evaluated with one common priority, page and contact draw.
Taking a draw below the mean precedes the construction of the regular
orders and of the two covers. -/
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

variable (L : C.KLabels X.shortMembers)

variable (U : Supply F)
variable {w : JointDraw V} {s : Coin V} {A : C.MarkBuy} {Q R : X.Orders} {Y : Coin V → C.MarkBuy}
    {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}

variable (N : ∀ i, C.TicketSite (X.entry i))


def fees : ℝ := ∑ i ∈ late X, ((N i).fee : ℝ)

/-- Sufficient local inputs for the remaining members. A flat register
contains individual uses only. A paired or switched use requires the
joint settlement in §18 before invoking such an input. -/
def Payments (d : ℕ) (p : ℝ) :=
  ∃ N : ∀ i, C.TicketSite (X.entry i), X.Flat (late X) N ∧
    ∃ (B : JointDraw V → Coin V → C.MarkBuy) (z : JointDraw V → Coin V → C.MarkTally)
      (M : JointDraw V → Coin V → X.Orders),
      (∀ w s, C.MarkBound (B w s) (z w s) d (p * packingNumber G)) ∧
      (∀ w s, serves X K L U N w s (B w s) (M w s)) ∧
      (𝔼 w, 𝔼 s, (C.tallyWeight (z w s) + X.totalOrders P (M w s))) + fees X N ≤
        86 * (late X).card

include h in
theorem first_terms :
    ((X.further \ X.unsettled).card : ℝ) + (early X).card ≤ packingNumber G :=
  (add_le_add le_rfl (Nat.cast_le.mpr (card_le_card
    (show early X ⊆ family X from sdiff_subset)))).trans (capacity X h)

include h hi in
theorem direct [Nonempty V] {d : ℕ} {p : ℝ} (hu' : Sufficient X (early X) U)
    (H : Payments X K P L U d p) :
    ∃ A : X.Balanced K P,
      Cut.IntegerBill (max 19 d) ((9+p) * packingNumber G)
        (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨N,hN,B,z,M,hz,hB,hb⟩ := H
  obtain ⟨Q,Y,u,hu,hy,hd⟩ := average X h hi P (early X) (supply X L U) (supply_ok X h L U hu')
    (fun _ ht => early_sub X ht) (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).2)
  obtain ⟨E,v,hv,hc,he⟩ := retained X h hi K
  obtain ⟨q,hq,hq'⟩ := team_local X h hi K P L N hN
  unfold fees at hb
  have ha :
      (𝔼 w, (((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w)) +
       q w + (𝔼 s, (C.tallyWeight (z w s) + X.totalOrders P (M w s))))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card := by
    rw [expect_add_distrib,expect_add_distrib]
    linarith only [hy,hq,hb]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty ha
  obtain ⟨A,R,a,hl,ht,hp,hr⟩ := hq' w
  have hm :
      (𝔼 s, (C.tallyWeight (u w s) + (C.tallyWeight (z w s) + X.totalOrders P (M w s)))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card -
        X.totalOrders P (Q w) - q w := by
    rw [expect_add_distrib]
    linarith only [hw]
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hm
  have hh := all_routes X h hi K L U N he (hd w) hr hp (hB w s)
  have hn :
      ((X.further \ X.unsettled).card : ℝ) + (early X).card + 3 * packingNumber G +
        p * packingNumber G ≤ (4 + p) * packingNumber G := by
    rw [add_mul]
    linarith only [first_terms X h]
  have hv' := (((hv.union (hu w s)).union hl).union (hz w s)).relax le_rfl hn
  have ht' := finish X h hi K P hh hv' (by
    rw [tally_add,tally_add,tally_add]
    linarith only [hs,hc,ht,sum_budget X h hi,merge_cost X P (Q w) R,
      merge_cost X P (merge X (Q w) R) (M w s)])
  rw [← max_assoc,show max 17 (max (max 4 12) 19) = 19 by decide,
      show (5:ℝ)+(4+p) = 9+p by ring] at ht'
  exact ht'

end Draft14
end
end Tuza.ColorPlan.RegularIndex

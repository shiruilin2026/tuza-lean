import Tuza.Draft22Direct

/-! # §22. A single price for the team and all its requesters

Here the priority purchases and the remaining requests can use the same
book and make the substitutions of §18. No second allowance is added.
The any-draw protection assertions refer to the purchases after switching.
-/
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



def Joint (d : ℕ) (p : ℝ) :=
  ∃ (z : JointDraw V → Coin V → ℝ),
    (𝔼 w, 𝔼 s, z w s) ≤ 86 * (team X).card + 86 * (late X).card + 14 * C.release.card ∧
    ∀ w s, ∃ (N : ∀ i, C.TicketSite (X.entry i)) (A B : C.MarkBuy) (a : C.MarkTally)
      (R M : X.Orders),
      C.MarkBound (fun b σ c => A b σ c ∪ B b σ c) a d (p * packingNumber G) ∧
      C.tallyWeight a + X.totalOrders P R + X.totalOrders P M ≤ z w s ∧
      X.TeamRoute K X.mainGroup (X.allRule L w) A R ∧
      Honors K A (X.claimList (late X) N) ∧ serves X K L U N w s B M

include h hi in
theorem shared {d : ℕ} {p : ℝ} (hu' : Sufficient X (early X) U)
    (H : Joint X K P L U d p) :
    ∃ A : X.Balanced K P, Cut.IntegerBill (max 17 d) ((6+p) * packingNumber G)
      (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨z,hz,hB⟩ := H
  obtain ⟨Q,Y,u,hu,hy,hd⟩ := average X h hi P (early X) (supply X L U) (supply_ok X h L U hu')
    (fun _ ht => early_sub X ht) (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).2)
  obtain ⟨E,v,hv,hc,he⟩ := retained X h hi K
  have ha :
      (𝔼 w, (((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w)) + (𝔼 s, z w s))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card := by
    rw [expect_add_distrib]
    linarith only [hy,hz]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty ha
  have hm : (𝔼 s, (C.tallyWeight (u w s) + z w s)) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card -
        X.totalOrders P (Q w) := by
    rw [expect_add_distrib]
    linarith only [hw]
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hm
  obtain ⟨N,A,B,a,R,M,hl,ht,hr,hp,hb⟩ := hB w s
  have hh := all_routes X h hi K L U N he (hd w) hr hp hb
  simp only [union_assoc] at hh
  have hn : ((X.further \ X.unsettled).card : ℝ) + (early X).card +
        p * packingNumber G ≤ (1 + p) * packingNumber G := by
    rw [add_mul,one_mul]
    exact add_le_add (first_terms X h) le_rfl
  have hv' := ((hv.union (hu w s)).union hl).relax le_rfl hn
  simp only [union_assoc] at hv'
  have ht' := finish X h hi K P hh hv' (by
    rw [tally_add,tally_add]
    linarith only [hs,hc,ht,sum_budget X h hi,merge_cost X P (Q w) R,
      merge_cost X P (merge X (Q w) R) M])
  rw [← max_assoc,show max 17 (max 4 12) = 17 by decide,
      show (5:ℝ)+(1+p) = 6+p by ring] at ht'
  exact ht'

end Draft14
end
end Tuza.ColorPlan.RegularIndex

import Tuza.UnsharedExpectation
import Tuza.UnsharedNetwork

/-! # A numerical bound valid for all patterns of simultaneous referrals -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
open Credits (bit halfPow)
open Credits.Priority (key wins_pair)
variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}

variable (hi' : i ∈ X.outsiders X.paidSitesAll) (H : X.GiantLong i f)

def uPrice (n d e k : ℕ) : ℚ :=
  195/2 + 4*k - 36 * halfPow e * uFloor d * (3/4)^n

include h hi hi' H

theorem u_credit :
    36 * halfPow (C.exteriorBases f).card * uFloor (X.uBills L M i f).card *
      (3/4)^(X.splitsLong X.paidSitesAll i f).card ≤
      X.longCredit X.paidSitesAll (X.uSelected L M)
        (X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible) i f := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  have hf : f ∈ X.entry i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,E,_⟩ := H
    exact E.first
  have hh (w : JointDraw V) :
      X.reservedLong X.paidSitesAll (X.uSelected L M) Q i f w true ⊆ X.uDrawn L M i f w := by
    intro T ht
    obtain ⟨ht,hd,⟨_,hn⟩|⟨hn,_,hu⟩⟩ := mem_filter.mp ht
    · exact False.elim (hn (X.long_fulfills h hf ht))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hd,hn,w,hu⟩,hu⟩
  have hu := X.u_discount h hi L M hi' H
  have hx := hu.trans (expect_le_expect (s := univ) fun w _ =>
    Credits.halfPow_anti (card_le_card (hh w)))
  have hx' := (mul_le_mul_of_nonneg_left hx (Credits.halfPow_nonneg
    (extraLong C f true).card)).trans (X.reserved_floor _ _ Q i f true)
  have he : extraLong C f true = C.exteriorBases f := rfl
  rw [he] at hx'
  rw [mul_assoc (36:ℚ) (halfPow _)]
  have h₀ : 0 ≤ uFloor (X.uBills L M i f).card := le_max_left _ _
  simpa using X.long_floor _ _ Q (le_refl (X.splitsLong X.paidSitesAll i f).card)
    hx' (X.retained_nonneg _ _ Q i f false) (by
      have := Credits.halfPow_nonneg (C.exteriorBases f).card
      positivity)

theorem u_estimate (K : C.BlockKit) (P : X.Plans) {z : ℝ}
    (hz : (uPrice (X.splitsLong X.paidSitesAll i f).card (X.uBills L M i f).card
      (C.exteriorBases f).card (X.enabledOrders P i f).card : ℝ) ≤ z) :
    X.MarkClaim K P X.paidSitesAll (X.uSelected L M) i z := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  let D := X.paidSitesAll
  let Y := X.uSelected L M
  apply X.giant_dynamic h hi K P D Y H Q
  have he : X.needLong D Y Q i f + X.longCredit D Y Q i f ≤ 58 := by
    unfold needLong longCredit retained
    linarith only [X.savings_bound h D Y Q i f true,X.savings_bound h D Y Q i f false]
  have hc := X.u_credit h hi L M hi' H
  let n := (X.splitsLong D i f).card
  let d := (X.uBills L M i f).card
  let e := (C.exteriorBases f).card
  let k := (X.enabledOrders P i f).card
  have hx : 79/2 + (4:ℚ)*k + X.needLong D Y Q i f ≤ uPrice n d e k := by
    change 36 * halfPow e * uFloor d * (3/4)^n ≤ X.longCredit D Y Q i f at hc
    unfold uPrice
    linarith only [hc,he]
  have hy := ((Rat.cast_le (K := ℝ)).mpr hx).trans hz
  push_cast at hy
  exact le_trans (add_le_add (add_le_add le_rfl (X.regular_price h hi P i f)) le_rfl) hy

end
end Tuza.ColorPlan.RegularIndex

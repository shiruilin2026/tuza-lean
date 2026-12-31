import Tuza.UnsharedCountDraw

/-! # A necessary numerical inequality using just the long-contact counts -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable (Q : X.Orders)
    {b : Bool} {w : JointDraw V} {s : Draw (ContactIndex V)} {p : Sym2 V}

def retained (i : Fin (singleCount F)) (f : Sym2 V) (b : Bool) :=
  𝔼 w, halfPow (X.fixedLong D L Q i f w b).card

def longCredit (i : Fin (singleCount F)) (f : Sym2 V) :=
  (36 * X.retained D L Q i f true + 22 * X.retained D L Q i f false) *
    (3/4)^(X.splitsLong D i f).card

theorem retained_nonneg (i : Fin (singleCount F)) (f : Sym2 V) (b : Bool) :
    0 ≤ X.retained D L Q i f b := expect_nonneg fun _ _ => Credits.halfPow_nonneg _

theorem retained_floor {n : ℕ} (hb : ∀ w, (X.fixedLong D L Q i f w b).card ≤ n) :
    halfPow n ≤ X.retained D L Q i f b := by
  rw [← Fintype.expect_const (ι := JointDraw V) (halfPow n)]
  exact expect_le_expect fun w _ => Credits.halfPow_anti (hb w)

theorem long_floor {n : ℕ} (hn : (X.splitsLong D i f).card ≤ n) {u v : ℚ}
    (hu : u ≤ X.retained D L Q i f true) (hv : v ≤ X.retained D L Q i f false)
    (hz : 0 ≤ 36*u+22*v) :
    (36*u + 22*v) * (3/4)^n ≤ X.longCredit D L Q i f := by
  exact mul_le_mul (by linarith only [hu,hv]) (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hn) (by positivity) (by linarith only [hu,hv,hz])

include h hi
theorem adaptive_giant (H : X.GiantLong i f)
    (hc : 23/2 + X.totalOrders P Q ≤ (↑(X.longCredit D L Q i f) : ℝ)) :
    X.MarkClaim K P D L i 86 := by
  apply X.giant_dynamic h hi K P D L H Q
  have hz : X.needLong D L Q i f + X.longCredit D L Q i f ≤ 58 := by
    unfold needLong longCredit retained
    linarith only [X.savings_bound h D L Q i f true,X.savings_bound h D L Q i f false]
  have hp := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at hp
  linarith only [hp,hc]

theorem long_shortfall (hu : i ∈ X.claimPending) (H : X.GiantLong i f) :
    ∃ L : C.KLabels X.shortMembers, X.longCredit X.paidSitesAll (X.selectedRule L)
      X.noRequests i f < 23/2 := by
  by_contra hn
  apply (mem_filter.mp hu).2
  intro K P L
  refine X.adaptive_giant h hi K P _ _ X.noRequests H ?_
  rw [X.no_orders,add_zero]
  have hq : 23/2 ≤ X.longCredit X.paidSitesAll (X.selectedRule L) X.noRequests i f :=
    le_of_not_gt fun hq => hn ⟨L,hq⟩
  have hp := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hp
  exact hp

end
end Tuza.ColorPlan.RegularIndex

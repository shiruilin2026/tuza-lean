import Tuza.UnsharedDuties

/-! # Explicit contact-count thresholds for giant singles -/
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

def keepLong (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) (b : Bool) :=
  (extraLong C f b).card + (X.reservedLong D L Q i f w b).card

theorem keepLong_le :
    (X.fixedLong D L Q i f w b).card ≤ X.keepLong D L Q i f w b :=
  (card_le_card (X.fixed_reserved D L Q)).trans (card_union_le _ _)

def rangeTest (n u v : ℕ) : ℚ :=
  (36 * halfPow u + 22 * halfPow v) * (3/4)^n

theorem credit_range {n u v : ℕ} (hn : (X.splitsLong D i f).card ≤ n)
    (hu : ∀ w, X.keepLong D L Q i f w true ≤ u)
    (hv : ∀ w, X.keepLong D L Q i f w false ≤ v) :
    rangeTest n u v ≤ X.longCredit D L Q i f := by
  exact X.long_floor D L Q hn (X.retained_floor D L Q
    (fun w => (X.keepLong_le D L Q).trans (hu w)))
    (X.retained_floor D L Q (fun w => (X.keepLong_le D L Q).trans (hv w)))
    (add_nonneg (mul_nonneg (by decide) (Credits.halfPow_nonneg _))
      (mul_nonneg (by decide) (Credits.halfPow_nonneg _)))

theorem credit_head {n u : ℕ} (hn : (X.splitsLong D i f).card ≤ n)
    (hu : ∀ w, X.keepLong D L Q i f w true ≤ u) :
    36 * halfPow u * (3/4)^n ≤ X.longCredit D L Q i f := by
  simpa using X.long_floor D L Q hn (X.retained_floor D L Q
    (fun w => (X.keepLong_le D L Q).trans (hu w)))
    (X.retained_nonneg D L Q i f false) (by
      simpa using mul_nonneg (show (0:ℚ) ≤ 36 by decide) (Credits.halfPow_nonneg u))

def smallRange (i : Fin (singleCount F)) (f : Sym2 V) : Prop :=
  let n := (X.splitsLong D i f).card
  let H (k : ℕ) := ∀ w, X.keepLong D L Q i f w true ≤ k
  let T (k : ℕ) := ∀ w, X.keepLong D L Q i f w false ≤ k
  (n ≤ 1 ∧ H 1) ∨ (n ≤ 3 ∧ H 0) ∨ (n ≤ 5 ∧ H 0 ∧ T 0) ∨
    (n ≤ 4 ∧ H 0 ∧ T 5) ∨ (n ≤ 3 ∧ H 1 ∧ T 1) ∨
    (n ≤ 2 ∧ H 1 ∧ T 3) ∨ (n ≤ 1 ∧ H 2 ∧ T 1) ∨
    (n = 0 ∧ H 2 ∧ T 3)

theorem credit_small (H : X.smallRange D L Q i f) : 23/2 ≤ X.longCredit D L Q i f := by
  rcases H with ⟨hn,hu⟩|⟨hn,hu⟩|⟨hn,hu,hv⟩|⟨hn,hu,hv⟩|⟨hn,hu,hv⟩|
    ⟨hn,hu,hv⟩|⟨hn,hu,hv⟩|⟨hn,hu,hv⟩
  · exact le_trans (by decide +kernel) (X.credit_head D L Q hn hu)
  · exact le_trans (by decide +kernel) (X.credit_head D L Q hn hu)
  · exact le_trans (by decide +kernel) (X.credit_range D L Q hn hu hv)
  · exact le_trans (by decide +kernel) (X.credit_range D L Q hn hu hv)
  · exact le_trans (by decide +kernel) (X.credit_range D L Q hn hu hv)
  · exact le_trans (by decide +kernel) (X.credit_range D L Q hn hu hv)
  · exact le_trans (by decide +kernel) (X.credit_range D L Q hn hu hv)
  exact le_trans (by decide +kernel) (X.credit_range D L Q hn.le hu hv)

include h hi
theorem giant_small (H : X.GiantLong i f) (hS : X.smallRange D L X.noRequests i f) :
    X.MarkClaim K P D L i 86 := by
  refine X.adaptive_giant h hi K P D L X.noRequests H ?_
  rw [X.no_orders,add_zero]
  have hp := (Rat.cast_le (K := ℝ)).mpr (X.credit_small D L X.noRequests hS)
  push_cast at hp
  exact hp

end
end Tuza.ColorPlan.RegularIndex

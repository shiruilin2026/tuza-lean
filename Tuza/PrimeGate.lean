import Tuza.PrimeGeometry

/-! # Combining a light nomination and the split on the short basic contact -/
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

variable {d p q l m a : Sym2 V}

open Credits (Permission bit)

def lightGate : Gate (ContactIndex V) := fun b _ => b = true

theorem units_light : units (lightGate (V := V)) = 72 := by
  unfold units
  rw [branches (fun b => 𝔼 s, bit (lightGate (V := V) b s))]
  norm_num [lightGate]

theorem joint_light (p : Permission) (d : Bool) (T : ContactIndex V) :
    units (fun b s => issued p d T b s ∧ lightGate b s) = 72 * fraction p true := by
  have h : (𝔼 s : Draw (ContactIndex V), bit (issued p d T true s)) = fraction p true :=
    (draw_mean T (fun t => bit (allow p d true t))).trans (allow_mean p d true)
  unfold units
  rw [branches (fun b => 𝔼 s, bit (issued p d T b s ∧ lightGate b s))]
  simp [lightGate,h]

def lightPrice (p : Permission) : ℚ :=
  87/2 - (116 * p.prob + 72 + 72 * fraction p true)/8 + p.fee + 27/4

theorem prime_price (i : Fin (singleCount F)) (T : Edges V) {E F' : Event V}
    (H : Matched E F') (r : Sym2 V) :
    Tuza.Requests.bill (cancelPair (X.outerGate D i T) lightGate E F' r) +
      X.designationFee i T true + 27/4 ≤ lightPrice (X.outerType D i T) := by
  have hp := H.price (X.outerGate D i T) lightGate r
  rw [outerGate,units_issue,units_light,joint_light] at hp
  rw [outerGate,← X.outer_fee D]
  exact add_le_add (add_le_add hp le_rfl) le_rfl

theorem light_le (p : Permission) : lightPrice p ≤ 143/4 := by
  cases p <;> norm_num [lightPrice, Permission.fee, Permission.prob, fraction]

theorem prime_rate (n : ℕ) (p : Permission)
    (ht : n ≤ 2 ∨ p = .paid ∨ p = .free ∨ n ≤ 5 ∧ p = .mutual) :
    116 * rate n + lightPrice p ≤ 86 := by
  have hc : rate n ≤ 1/2 := by linarith only [duo_rate_cap n]
  rcases ht with hn|rfl|rfl|⟨hn,rfl⟩
  · have hr : rate n ≤ 3/8 := (duo_rate hn).trans (by decide +kernel)
    linarith only [hr,light_le p]
  · have hr : lightPrice .paid ≤ 28 := by decide +kernel
    linarith only [hr,hc]
  · have hr : lightPrice .free ≤ 28 := by decide +kernel
    linarith only [hr,hc]
  have hr := duo_rate hn
  have hh : 116 * rate 5 + lightPrice .mutual ≤ 86 := by decide +kernel
  linarith only [hr,hh]

end
end Tuza.ColorPlan.RegularIndex

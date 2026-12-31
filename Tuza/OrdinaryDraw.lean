import Tuza.RequestPair

/-! # Permissions on the two ordinary designations of class P (§14)

The owners of a mutual contact use opposite halves of the same draw.
Distinct contacts use separate coordinates. Only the common branch coin
is needed for two tails requests.
-/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit Permission jointFloor)
open scoped BigOperators Classical
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g l r m p q : Sym2 V} {a x : V} {i j : I}

def allow (p : Permission) (side b : Bool) (t : Fin 72) : Prop :=
  match p with
  | .paid | .free => True
  | .mutual => if side then t.val < 36 else ¬ t.val < 36
  | .tails => b = false

def fraction (p : Permission) (b : Bool) : ℚ :=
  match p with
  | .paid | .free => 1
  | .mutual => 1/2
  | .tails => bit (b = false)

theorem mutual_exclusive (side b : Bool) (t : Fin 72) :
    allow .mutual (!side) b t ↔ ¬allow .mutual side b t := by
  cases side <;> simp [allow]

theorem bit_inter (A B : Prop) : bit (A ∧ B) = bit A * bit B := by
  by_cases h : A <;> simp [h]

theorem bit_inverse (A : Prop) : bit (¬A) = 1 - bit A := by
  by_cases h : A <;> simp [h]

theorem allow_mean (p : Permission) (s b : Bool) :
    (𝔼 t, bit (allow p s b t)) = fraction p b := by
  cases p
  · simp [allow,fraction]
  · simp [allow,fraction]
  · cases s
    · simp only [allow,Bool.false_eq_true,↓reduceIte,bit_inverse,expect_sub_distrib,
        Fintype.expect_const,fraction]
      rw [below (by decide)]
      norm_num
    simp only [allow,↓reduceIte,fraction]
    rw [below (by decide)]
    norm_num
  simp [allow,fraction]

abbrev Gate (I : Type*) := Bool → Draw I → Prop

def units (A : Gate I) : ℚ := 116 * 𝔼 t, 𝔼 s, bit (A (heads t) s)

def issued (p : Permission) (d : Bool) (i : I) : Gate I := fun b s => allow p d b (s i)

theorem units_issue (p : Permission) (d : Bool) (i : I) :
    units (issued p d i) = 116 * p.prob := by
  have h (b) : (𝔼 s : Draw I, bit (issued p d i b s)) = fraction p b :=
    (draw_mean i (fun t => bit (allow p d b t))).trans (allow_mean p d b)
  simp only [units,h,branches]
  cases p <;> norm_num [fraction,Permission.prob]

theorem units_joint (p q : Permission) (d w : Bool) (hne : i ≠ j) :
    units (fun b s => issued p d i b s ∧ issued q w j b s) = 116 * jointFloor p q := by
  have h (b) : (𝔼 s : Draw I, bit (issued p d i b s ∧ issued q w j b s)) =
      fraction p b * fraction q b := by
    simp only [issued,bit_inter]
    rw [fresh_test i (fun t => bit (allow p d b t)) (fun s => bit (allow q w b (s j)))
      (by intro s t hh; rw [hh j hne.symm]),draw_mean j (fun t => bit (allow q w b t)),
      allow_mean,allow_mean]
  simp only [units,h]
  rw [branches (fun b => fraction p b * fraction q b)]
  cases p <;> cases q <;> norm_num [fraction,jointFloor,Permission.prob]

theorem gate_bill (A : Gate I) (W : Event V) :
    charge (fun b s c => A b s ∧ W c) = units A * mass W := by
  simp only [charge,price,units,mass,bit_inter,← mul_expect,← expect_mul,mul_assoc]

end
end Tuza.Requests

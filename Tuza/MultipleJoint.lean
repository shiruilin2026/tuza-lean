import Tuza.ThirdPermission

/-! # Realizing the two permission prices of §§16 and 17

Random priorities are a single uniform permutation. In the subset
case the two grants may follow arbitrary finite laws on separate
coordinates. Their edge activations use one common vertex coloring.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


open Tuza.Tickets
open Tuza.Credits (bit halfPow phi)
open Tuza.Credits.Priority
open scoped Classical BigOperators
noncomputable section

theorem priority_half {E : Type*} [Fintype E] [DecidableEq E] {e f : E} (hne : e ≠ f) :
    (𝔼 π : Equiv.Perm E, bit (key π e < key π f)) = 1/2 := by
  have hh : (𝔼 π : Equiv.Perm E, bit (key π e < key π f)) =
      𝔼 π : Equiv.Perm E, bit (key π f < key π e) := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap e f))
    intro π
    simp [key]
  have ha : (𝔼 π : Equiv.Perm E, bit (key π e < key π f)) +
      (𝔼 π : Equiv.Perm E, bit (key π f < key π e)) = 1 := by
    rw [← expect_add_distrib,← Fintype.expect_const (ι := Equiv.Perm E) (1 : ℚ)]
    apply expect_congr rfl
    intro π _
    rcases lt_or_gt_of_ne (fun he => hne (key_injective π he) : key π e ≠ key π f)
      with ht|ht <;> simp [ht,not_lt_of_ge ht.le]
  linarith only [ha,hh]

theorem joint_priority (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (D : C.Tests e R) (hne : e ∉ R) (hc : R.card = 2) :
    72 * (𝔼 π : Equiv.Perm (Sym2 V), mass (longTake e (earlier π e R))) ≤ 15 := by
  have H : (𝔼 π : Equiv.Perm (Sym2 V), mass (longTake e (earlier π e R))) ≤
      𝔼 π : Equiv.Perm (Sym2 V), (1/2 - halfPow (earlier π e R).card / 2) := by
    apply expect_le_expect
    intro π _
    rw [← Credits.halfPow_succ]
    exact longTake_bound hf he (fun _ ht => D _ (mem_filter.mp ht).1)
  rw [expect_sub_distrib,Fintype.expect_const,← expect_div,rank_mean R hne,hc] at H
  linarith only [H,Credits.shared_splits]

def twoPermits (p q : Sym2 V) (P Q : Prop) :=
  (if P then ∅ else ({p} : Finset _)) ∪ (if Q then ∅ else ({q} : Finset _))

omit [Fintype V] in
theorem twoPermits_want (P Q : Prop) (c : V → Bool) :
    longTake e (twoPermits p q P Q) c ↔
      (¬P ∧ Simultaneous c e p) ∨ (¬Q ∧ Simultaneous c e q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [twoPermits,longTake,hp,hq]

theorem twoPermits_bound (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (hp : C.Trial e p) (hq : C.Trial e q) (P Q : Prop) :
    mass (longTake e (twoPermits p q P Q)) ≤ 1/2 - ((1 + bit P)/2)*((1 + bit Q)/2)/2 := by
  have D : C.Tests e (twoPermits p q P Q) := by
    intro a ha
    by_cases hP : P <;> by_cases hQ : Q <;> simp [twoPermits,hP,hQ] at ha <;> grind only
  apply le_trans (longTake_bound hf he D)
  apply sub_le_sub_left
  by_cases hP : P <;> by_cases hQ : Q <;> simp [twoPermits,hP,hQ]
  all_goals first
    | decide +kernel
    | exact (by decide +kernel : (2:ℚ)⁻¹ * 2⁻¹/2 ≤ halfPow 3).trans
        (Credits.halfPow_anti (Nat.succ_le_succ (card_le_two (a := p) (b := q))))

theorem joint_subset {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet) (hp : C.Trial e p) (hq : C.Trial e q)
    (P : I → Prop) (Q : J → Prop) (hP : 13/24 ≤ 𝔼 i, bit (P i)) (hQ : 1/2 ≤ 𝔼 j, bit (Q j)) :
    72 * (𝔼 i, 𝔼 j, mass (longTake e (twoPermits p q (P i) (Q j)))) ≤ 243/16 := by
  have H := expect_le_expect (s := (univ : Finset I)) fun i _ =>
    expect_le_expect (s := (univ : Finset J)) fun j _ => twoPermits_bound hf he hp hq (P i) (Q j)
  simp only [expect_sub_distrib,Fintype.expect_const,← expect_div,← mul_expect,
    ← expect_mul,expect_add_distrib] at H
  have he₁ : (1 + 13/24)/2 ≤ (1 + 𝔼 i, bit (P i))/2 := by linarith
  have he₂ : (1 + 1/2)/2 ≤ (1 + 𝔼 j, bit (Q j))/2 := by linarith
  have hh := mul_le_mul he₁ he₂ (by norm_num) (by linarith)
  linarith only [H,hh]

end
end Tuza.ColorPlan

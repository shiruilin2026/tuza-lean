import Tuza.RegularPriority

/-! # Probabilities of two prescribed color classes

All vertex bits are sampled independently and uniformly. The probability
of the two desired classes up to simultaneous reversal depends on the
number of distinct vertices specified.
-/
namespace Tuza.Credits
open Finset
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {x y : V}

def bit (p : Prop) : ℚ := if p then 1 else 0

@[simp] theorem bit_yes {p : Prop} (hp : p) : bit p = 1 := ite_eq_left hp
@[simp] theorem bit_no {p : Prop} (hp : ¬p) : bit p = 0 := ite_eq_right hp
theorem bit_le {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  split_ifs <;> norm_num
  tauto

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

namespace Colors

private def flipAt (v : V) (c : V → Bool) : V → Bool :=
  fun w => if w = v then !c w else c w

omit [Fintype V] in
private theorem involutive (v : V) : Function.Involutive (flipAt v) := by
  intro c
  ext w
  by_cases h : w = v <;> simp [flipAt,h]

theorem assignment (A : Finset V) (f : V → Bool) :
    (𝔼 c : V → Bool, bit (∀ v ∈ A, c v = f v)) = halfPow A.card := by
  induction A using Finset.induction_on with
  | empty => simp [halfPow,bit]
  | @insert v A hv ih =>
    let p (c : V → Bool) := bit (∀ w ∈ insert v A, c w = f w)
    have heq : (𝔼 c, p (flipAt v c)) = 𝔼 c, p c :=
      Fintype.expect_bijective _ (involutive v).bijective _ _ fun _ => rfl
    have hsum : (𝔼 c, p (flipAt v c)) + (𝔼 c, p c) = halfPow A.card := by
      rw [← expect_add_distrib,← ih]
      apply expect_congr rfl
      intro c _
      have flipEq : (∀ w ∈ A, flipAt v c w = f w) ↔ (∀ w ∈ A, c w = f w) := by
        apply forall_congr'
        intro w
        apply forall_congr'
        intro hw
        simp [flipAt,ne_of_mem_of_not_mem hw hv]
      simp only [p,forall_mem_insert,flipEq,show flipAt v c v = !c v by simp [flipAt]]
      cases hc : c v <;> cases hf : f v <;> simp [bit]
    rw [heq] at hsum
    rw [card_insert_of_notMem hv,halfPow_succ]
    change (𝔼 c, p c) = _
    linarith

def align (A B : Finset V) (c : V → Bool) : Prop :=
  ∃ b : Bool, (∀ v ∈ A, c v = b) ∧ ∀ v ∈ B, c v = !b

theorem align_mean {A B : Finset V} (ha : A.Nonempty) (hd : Disjoint A B) :
    (𝔼 c : V → Bool, bit (align A B c)) = 2 * halfPow (A.card + B.card) := by
  let f (b : Bool) (v : V) := if v ∈ A then b else !b
  have hh (c : V → Bool) (b : Bool) : (∀ v ∈ A ∪ B, c v = f b v) ↔
      (∀ v ∈ A, c v = b) ∧ (∀ v ∈ B, c v = !b) := by
    constructor
    · intro H
      exact ⟨fun v hv => by simpa [f,hv] using H v (mem_union_left _ hv),
        fun v hv => by simpa [f,disjoint_right.mp hd hv] using H v (mem_union_right _ hv)⟩
    rintro ⟨hl,hr⟩ v hv
    rcases mem_union.mp hv with hv|hv
    · simp [f,hv,hl v hv]
    simp [f,disjoint_right.mp hd hv,hr v hv]
  rw [← card_union_of_disjoint hd,two_mul]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (assignment (A ∪ B) (f false)) (assignment (A ∪ B) (f true)))
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro c _
  simp only [hh,align,Bool.exists_bool]
  have hbit (p q : Prop) (hn : p → q → False) : bit (p ∨ q) = bit p + bit q := by
    unfold bit
    split_ifs <;> norm_num <;> tauto
  apply hbit
  obtain ⟨v,hv⟩ := ha
  exact fun h₁ h₂ => Bool.false_ne_true ((h₁.1 v hv).symm.trans (h₂.1 v hv))

theorem align_bound {A B : Finset V} {P : (V → Bool) → Prop}
    {n : ℕ} (ha : A.Nonempty) (hd : Disjoint A B) (hc : A.card + B.card ≤ n + 1)
    (hp : ∀ c, align A B c → P c) : halfPow n ≤ 𝔼 c : V → Bool, bit (P c) := by
  have h := expect_le_expect (s := (univ : Finset (V → Bool))) (fun c _ => bit_le (hp c))
  rw [align_mean ha hd] at h
  have hn := halfPow_anti hc
  rw [halfPow_succ] at hn
  linarith

end Colors
end
end Tuza.Credits

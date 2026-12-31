import Tuza.LateFour

/-! # Buying the two common reds in lieu of activated demands (§21) -/
namespace Tuza.Requests.Four
open Finset Sym2 Tickets ColorPlan
open Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v w : V}


def Ftest (x z u v w : V) : Event V :=
  anyAct s(x, z) {s(x, u), s(z, v), s(z, w)}

def Gtest (y z u : V) : Event V := act s(y, z) s(y, u)

def Htest (x y v w : V) : Event V :=
  fun c => act s(x, y) s(y, v) c ∨ act s(x, y) s(y, w) c

open Classical in
def normal (x y z u v w : V) (c : V → Bool) : Finset (Sym2 V) :=
  ((if Ftest x z u v w c then {s(x, z)} else ∅) ∪
    (if Gtest y z u c then {s(y, z)} else ∅)) ∪
    (if Htest x y v w c then {s(x, y)} else ∅)

open Classical in
def pay (x y z u v w : V) (c : V → Bool) : Finset (Sym2 V) :=
  if old x y z u v w c then {s(z, u)}
  else if first x y z u v w c then {s(x, v)}
  else if second x y z u v w c then {s(x, w)}
  else normal x y z u v w c

def Covers (x y z u v w : V) (c : V → Bool) (B : Finset (Sym2 V)) :=
  (act s(x, z) s(x, u) c → Hits B {s(x, z), s(x, u), s(z, u)}) ∧
  (act s(y, z) s(y, u) c → Hits B {s(y, z), s(y, u), s(z, u)}) ∧
  (act s(x, z) s(z, v) c → Hits B {s(x, z), s(z, v), s(x, v)}) ∧
  (act s(x, z) s(z, w) c → Hits B {s(x, z), s(z, w), s(x, w)}) ∧
  (act s(x, y) s(y, v) c → Hits B {s(x, y), s(y, v), s(x, v)}) ∧
  (act s(x, y) s(y, w) c → Hits B {s(x, y), s(y, w), s(x, w)})

omit [Fintype V] in
theorem normal_covers (x y z u v w : V) (c : V → Bool) :
    Covers x y z u v w c (normal x y z u v w c) := by
  have hf (ha : Ftest x z u v w c) : s(x, z) ∈ normal x y z u v w c := by simp [normal, ha]
  have hg (ha : Gtest y z u c) : s(y, z) ∈ normal x y z u v w c := by simp [normal, ha]
  have hh (ha : Htest x y v w c) : s(x, y) ∈ normal x y z u v w c := by simp [normal, ha]
  exact ⟨fun ha => ⟨_, hf ⟨_, by simp, ha⟩, by simp⟩, fun ha => ⟨_, hg ha, by simp⟩,
    fun ha => ⟨_, hf ⟨_, by simp, ha⟩, by simp⟩, fun ha => ⟨_, hf ⟨_, by simp, ha⟩, by simp⟩,
    fun ha => ⟨_, hh (.inl ha), by simp⟩, fun ha => ⟨_, hh (.inr ha), by simp⟩⟩

omit [Fintype V] in
theorem covers (x y z u v w : V) (c : V → Bool) :
    Covers x y z u v w c (pay x y z u v w c) := by
  unfold pay
  split
  next h =>
    obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := old_state h
    simp [Covers, Hits, h₁, h₂, h₃, h₄]
  split
  next h =>
    obtain ⟨h₁, h₂, _, h₃, _, h₄⟩ := first_state h
    simp [Covers, Hits, h₁, h₂, h₃, h₄]
  split
  next h =>
    obtain ⟨h₁, h₂, h₃, _, h₄, _⟩ := second_state h
    simp [Covers, Hits, h₁, h₂, h₃, h₄]
  exact normal_covers ..

omit [Fintype V] in
theorem normal_size (x y z u v w : V) (c : V → Bool) :
    ((normal x y z u v w c).card : ℚ) ≤ bit (Ftest x z u v w c) + bit (Gtest y z u c)
      + bit (Htest x y v w c) := by
  classical
  unfold normal
  refine le_trans (Nat.cast_le.mpr ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  by_cases hf : Ftest x z u v w c <;> by_cases hg : Gtest y z u c <;>
    by_cases hh : Htest x y v w c <;> norm_num [hf, hg, hh]

omit [Fintype V] in
theorem saving (x y z u v w : V) (c : V → Bool) :
    ((pay x y z u v w c).card : ℚ) + bit (old x y z u v w c) + bit (first x y z u v w c)
      + bit (second x y z u v w c) ≤
      bit (Ftest x z u v w c) + bit (Gtest y z u c) + bit (Htest x y v w c) := by
  by_cases ho : old x y z u v w c
  · have ha := old_state ho
    have hf : ¬ first x y z u v w c := fun he => (first_state he).1 ha.1
    have hs : ¬ second x y z u v w c := fun he => (second_state he).1 ha.1
    simp [pay, ho, hf, hs, Ftest, Gtest, Htest, anyAct, ha]
  by_cases hf : first x y z u v w c
  · have ha := first_state hf
    have hs : ¬ second x y z u v w c := fun he => (second_state he).2.2.1 ha.2.2.1
    simp [pay, ho, hf, hs, Ftest, Gtest, Htest, anyAct, ha]
  by_cases hs : second x y z u v w c
  · have ha := second_state hs
    simp [pay, ho, hf, hs, Ftest, Gtest, Htest, anyAct, ha]
  simpa [ho, hf, hs, pay] using normal_size x y z u v w c

end
end Tuza.Requests.Four

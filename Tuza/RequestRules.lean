import Tuza.RequestBits
import Tuza.RequestBill
import Tuza.CreditsPrices

/-! # Short-demand protection and permission rules (§19)

A transfer is booked to the requester and credited to the recipient.
The recipient's budget must cover actual purchases on the complementary
event. This model separates that obligation from direct edge purchases. -/
namespace Tuza.Requests
open Finset Sym2 Tickets
open Credits (bit)
open scoped BigOperators
noncomputable section

/-- The ordinary individual designation includes P, O and short M.
The last case records a specified fraction of the 72 heads units. -/
inductive Neighbor
  | protectedEnd
  | regular (enabled : Bool)
  | longK
  | longU
  | longY
  | priorityBP
  | priorityL
  | priorityC (multiple : Bool)
  | dispensable
  | multipleAddition
  | ordinary
  | longM
  | individual (n : ℕ) (valid : n ≤ 48)
  deriving DecidableEq

structure Rule where
  policy : Policy
  transfer : ℚ

def Rule.cost (D : Rule) := D.transfer + D.policy.weight / 4

def routine : Neighbor → Rule
  | .protectedEnd => ⟨.never, 0⟩
  | .regular enabled => ⟨.never, if enabled then 39/4 else 0⟩
  | .longK => ⟨.never, 1 + 11/3⟩
  | .longU => ⟨.never, 17/2⟩
  | .longY => ⟨.never, 9⟩
  | .priorityBP => ⟨.never, 15/2⟩
  | .priorityL => ⟨.never, 3/4⟩
  | .priorityC multiple => ⟨.never, if multiple then 43/4 else 12⟩
  | .dispensable | .multipleAddition => ⟨.never, 39/4⟩
  | .ordinary => ⟨.tails, 0⟩
  | .longM => ⟨.portion 44, 0⟩
  | .individual n h => ⟨.portion n (by omega), 0⟩

/-- With one paired red, charge only sole activations of the second
contact. In the last line no additional request on tails is sent. -/
def remaining : Neighbor → Rule
  | .regular enabled => routine (.regular enabled)
  | .ordinary => routine .ordinary
  | .longM => routine .longM
  | .individual n h => routine (.individual n h)
  | .protectedEnd => routine .protectedEnd
  | _ => ⟨.fullHead, 0⟩

theorem routine_bound (N : Neighbor) : (routine N).cost ≤ 12 := by
  cases N <;> norm_num [routine, Rule.cost, Policy.weight, Policy.never, Policy.tails,
    Policy.portion] <;> try (split <;> norm_num)
  rename_i n hn
  linarith [(show (n : ℚ) ≤ 48 by exact_mod_cast hn)]

theorem remaining_bound (N : Neighbor) :
    (remaining N).transfer + (remaining N).policy.weight / 8 ≤ 39/4 := by
  cases N <;> norm_num [remaining, routine, Policy.weight, Policy.never, Policy.fullHead,
    Policy.tails, Policy.portion] <;> try (split <;> norm_num)
  rename_i n hn
  linarith [(show (n : ℚ) ≤ 48 by exact_mod_cast hn)]

/-- Restricted D′ supplies half permission to the long M designation.
The two exceptional payment methods below are analyzed separately. -/
def restricted (N : Neighbor) : Rule :=
  match N with
  | .longM => ⟨.portion 36, 0⟩
  | _ => routine N

theorem restricted_cases (N : Neighbor) :
    (restricted N).cost ≤ 43/4 ∨ N = .ordinary ∨ N = .priorityC false ∨
      ∃ k h, N = .individual k h ∧ 43 < k := by
  cases N with
  | individual k h =>
    by_cases he : 43 < k
    · exact .inr (.inr (.inr ⟨k, h, rfl, he⟩))
    left
    norm_num [restricted, routine, Rule.cost, Policy.portion, Policy.weight]
    linarith [(show (k : ℚ) ≤ 43 by exact_mod_cast (show k ≤ 43 by omega))]
  | priorityC multiple =>
    cases multiple
    · exact .inr (.inr (.inl rfl))
    left
    norm_num [restricted, routine, Rule.cost, Policy.never, Policy.portion, Policy.weight]
  | regular enabled =>
    cases enabled <;> left <;>
      norm_num [restricted, routine, Rule.cost, Policy.never, Policy.portion, Policy.weight]
  | ordinary => exact .inr (.inl rfl)
  | _ =>
    left; norm_num [restricted, routine, Rule.cost, Policy.never, Policy.portion, Policy.weight]

theorem long_Y (j : ℕ) :
    30 ≤ 29/2 + 36 * Credits.halfPow j + (routine .longY).transfer * j - 2 * 5 := by
  have h := Credits.requestNet_le_bounded (p := 1) (by norm_num) 9 j
  unfold Credits.requestNet at h
  change 30 ≤ 29/2 + 36 * Credits.halfPow j + 9 * j - 2 * 5
  linarith only [h, Credits.fan_Y j]

variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {e f r : Sym2 V} {a x : V}

abbrev Purchase (I V : Type*) := Basket I (V → Bool) (Sym2 V)

def long (I : Type*) (e : Sym2 V) : Purchase I V :=
  buy (fun _ _ c => crossing e c) e

theorem long_bill (I : Type*) [DecidableEq I] [Fintype I] (hx : x ≠ a) :
    bill (long I s(a,x)) = 58 := by
  rw [long, bill_buy, charge_always]
  change 116 * mass (crossing s(a,x)) = 58
  rw [cross_mean hx]
  norm_num

def direct (D : Rule) (i : I) (e f r : Sym2 V) : Purchase I V :=
  buy (take D.policy i (act e f)) r

def complementary (D : Rule) (i : I) (e f : Sym2 V) : Purchase I V :=
  buy (fun b s c => ¬ D.policy.granted b (s i) ∧ act e f c) f

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem protect (D : Rule) (i : I) (b : Bool) (s : Draw I) (c : V → Bool)
    (ha : act e f c) :
    Hits (direct D i e f r b s c ∪ complementary D i e f b s c) {e, f, r} ∧
    (direct D i e f r b s c = ∅ ∨ complementary D i e f b s c = ∅) := by
  by_cases h : D.policy.granted b (s i)
  · exact ⟨⟨r, mem_union_left _ (mem_buy (p := take D.policy i (act e f)) ⟨h, ha⟩),
      by simp⟩, .inr (by simp [complementary, buy, h])⟩
  exact ⟨⟨f, mem_union_right _ (mem_buy (p := fun b s c =>
    ¬ D.policy.granted b (s i) ∧ act e f c) ⟨h, ha⟩), by simp⟩,
    .inl (by simp [direct, buy, take, h])⟩

theorem direct_bill (ht : {e, f, r} ∈ triangles G) (D : Rule) (i : I) :
    bill (direct D i e f r) + D.transfer = D.cost := by
  rw [direct, bill_buy, charge_take]
  change D.policy.weight * mass (act e f) + _ = _
  rw [activation ht, Rule.cost]
  ring

theorem complement_bill (ht : {e, f, r} ∈ triangles G) (D : Rule) (i : I) :
    bill (complementary D i e f) = 29 - D.policy.weight / 4 := by
  have hh := charge_disjoint (A := take D.policy i (act e f))
    (B := fun b s c => ¬ D.policy.granted b (s i) ∧ act e f c)
    (fun _ _ _ h1 h2 => h2.1 h1.1)
  rw [show (fun b s c => take D.policy i (act e f) b s c ∨
    ¬ D.policy.granted b (s i) ∧ act e f c) = (fun _ _ c => act e f c) by
      ext b s c; unfold take; tauto, charge_always, charge_take] at hh
  rw [complementary, bill_buy]
  have he : (𝔼 c, bit (act e f c)) = 1/4 := activation ht
  rw [he] at hh
  linarith only [hh]

theorem routine_bill (ht : {e, f, r} ∈ triangles G) (N : Neighbor) (i : I) :
    bill (direct (routine N) i e f r) + (routine N).transfer ≤ 12 := by
  rw [direct_bill ht]
  exact routine_bound N

end
end Tuza.Requests

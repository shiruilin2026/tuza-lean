import Tuza.Comparison
import Tuza.CreditsPlan
import Tuza.CreditsPrices

/-!
# From local prices to the comparison ledger (§§12, 18, 22–23)

We average the demand table over finite weighted outcomes, use the enabling
probabilities of a rounded plan, and insert the ticket estimates into the
ledger. A graph application must still justify the demand distributions,
the costs of purchases and transfers, and the bounds for the other singles.
-/

namespace Tuza.Credits
open Finset
noncomputable section

/-- One realization of the enabled neighbors and incoming requests. -/
structure Outcome where
  i : ℕ
  m : ℕ
  j : ℕ
  i' : ℕ
  m' : ℕ
  j' : ℕ

namespace Outcome

def degree (o : Outcome) : ℝ := o.i + (o.i' : ℝ)

def requests (o : Outcome) : ℝ :=
  9 * (o.m + o.m' : ℝ) + 4 * (o.j + o.j' : ℝ)

/-- Savings in both cut branches, excluding transfers. -/
def gain (o : Outcome) (a b : Row) : ℝ :=
  (localG a o.i o.m o.j : ℝ) + (localG b o.i' o.m' o.j' : ℝ) - o.requests

theorem credit (o : Outcome) {a b : Row} {K γ : ℚ} (h : Admissible a b K γ o.i') :
    30 + 1/4 + (γ : ℝ) * ((K : ℝ) - o.degree) ≤ o.gain a b + o.requests := by
  have hq := local_pair o.i o.m o.j o.i' o.m' o.j' h
  unfold degree gain
  rw [sub_add_cancel]
  have ht := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at ht
  exact ht

end Outcome

/-- Distribution conditional on a particular single being enabled.
The probabilities themselves may be arbitrary real numbers. -/
structure Mix where
  a : Row
  b : Row
  K : ℚ
  γ : ℚ
  n : ℕ
  prob : Fin (n + 1) → ℝ
  outcome : Fin (n + 1) → Outcome
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  valid : ∀ i, Admissible a b K γ (outcome i).i'

namespace Mix
variable (M : Mix)

def degree : ℝ := ∑ i, M.prob i * (M.outcome i).degree

def gain : ℝ := ∑ i, M.prob i * (M.outcome i).gain M.a M.b

def requests : ℝ := ∑ i, M.prob i * (M.outcome i).requests

theorem mean_credit :
    30 + 1/4 + (M.γ : ℝ) * ((M.K : ℝ) - M.degree) ≤ M.gain + M.requests := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((M.outcome i).credit (M.valid i)) (M.nonneg i))
  simp only [mul_add, mul_sub, ← mul_assoc] at h
  have he (i : Fin (M.n + 1)) :
      M.prob i * M.γ * (M.outcome i).degree = M.γ * (M.prob i * (M.outcome i).degree) := by
    ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, M.total] at h
  unfold degree gain requests
  linarith only [h]

private theorem slope : 0 ≤ (M.γ : ℝ) ∧ (M.γ : ℝ) ≤ 2 := by
  have H {a b : Row} {K γ : ℚ} {d : ℕ} (h : Admissible a b K γ d) :
      γ = 1 ∨ γ = 2 := by cases h <;> simp
  rcases H (M.valid 0) with h | h <;> norm_num [h]

/-- The exact quarter-unit contribution used by `Ledger.perSingle`. At a
disabled single the argument needs no conditional degree estimate. -/
theorem per_single {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 0 < p → M.degree ≤ M.K + 2 * (1 - p)) :
    116 - p * M.gain + 1/4 ≤ 86 + 44 * (1 - p) + p * M.requests := by
  rcases hp.eq_or_lt with he | h
  · rw [← he]
    norm_num
  have hb : 30 + 1/4 - 2 * M.γ * (1 - p) ≤ M.gain + M.requests := by
    linarith only [M.mean_credit, mul_le_mul_of_nonneg_left (hd h) M.slope.1]
  have hg : 0 ≤ 14 - 1/4 - 2 * (M.γ : ℝ) * p := by
    linarith only [M.slope.2, mul_le_mul_of_nonneg_left hp' M.slope.1]
  linarith only [mul_le_mul_of_nonneg_left hb hp, mul_nonneg hg (sub_nonneg.mpr hp')]

end Mix

/-- The pairs (cost bound, contributions) from the released-base cases.
The two exceptional forms specify which discount is being used. Class G
requires the simultaneous saving in the last step of §18. -/
inductive TicketQuote : ℚ → ℚ → Prop
  | basic (l m b : ℕ) (hne : l ≠ 2 ∨ m ≠ 0 ∨ b ≠ 1) :
      TicketQuote (U l m b) (C l m b)
  | independent :
      TicketQuote (36 * (1 - halfPow 1 * (3/4)^2) + 22 * (1 - (3/4)^2)) (C 2 0 1)
  | reciprocal : TicketQuote (U 2 0 1 - 72 * halfPow 5) (C 2 0 1)
  | one (l m b : ℕ) :
      TicketQuote (collective 1 l m b) (C l m b + 28 - singleAllowance l m b)
  | two (l m b : ℕ) :
      TicketQuote (collective 2 l m b) (C l m b + 27/2 + 16)
  | many (h l m b : ℕ) (hh : 3 ≤ h) :
      TicketQuote (collective h l m b) (C l m b + 27/2 * h)
  | individual (h l m b : ℕ) (h₁ : 1 ≤ h) (h₂ : h ≤ 2) :
      TicketQuote ((1 - (h : ℚ)/4) * U l m b + 261/8 * h) (C l m b + 28 * h)
  | mixed (g h l m b : ℕ) (hg : 1 ≤ g) :
      TicketQuote (collective (g + h) l m b - 58 * halfPow (3 + (g + h + l + m + b - 1)))
        (14 * g + 27/2 * h + C l m b)
  | large (g h l m b : ℕ) (hu : 9 ≤ g + h + l + m + b) :
      TicketQuote 58 (14 * g + 27/2 * h + C l m b)

theorem TicketQuote.bound {u c : ℚ} (h : TicketQuote u c) : u ≤ 14 + c := by
  cases h with
  | basic l m b hn => linarith only [basic_ticket l m b hn]
  | independent => linarith only [exceptional_ticket.2.1]
  | reciprocal => linarith only [exceptional_ticket.2.2]
  | one l m b => linarith only [collective_one l m b]
  | two l m b => linarith only [collective_two l m b]
  | many h l m b hh => linarith only [collective_many h l m b hh]
  | individual h l m b h₁ h₂ => linarith only [individual_ticket h l m b h₁ h₂]
  | mixed g h l m b hg =>
    have hs := mixed_after_saving g h l m b hg
    rw [← collective_expansion] at hs
    linarith only [hs]
  | large g h l m b hu => linarith only [large_ticket g h l m b hu]

/-- Realized prices may be below the quoted upper bound and a purchaser
may contribute more than the required price. -/
def PricedBase (joint charge : ℝ) : Prop :=
  ∃ u c : ℚ, TicketQuote u c ∧ joint ≤ u ∧ (c : ℝ) ≤ charge

theorem PricedBase.bound {joint charge : ℝ} (h : PricedBase joint charge) :
    joint ≤ 14 + charge := by
  obtain ⟨u,c,hq,hu,hc⟩ := h
  have ht := (Rat.cast_le (K := ℝ)).mpr hq.bound
  push_cast at ht
  linarith

variable {s J : ℕ} {E R : Type*} [DecidableEq E] [Fintype R]
  {regular : Finset (Fin s)} {owner : R → regular} {e f : R → E}

/-- Inputs to the aggregation. Each regular single supplies its conditional
distribution, the degree estimate, the correction-cost estimate, and the
incoming transfers. Every released base receives a specific §18 quote.
The other singles still need their own local inequalities. -/
structure Pricing (P : RegularPlan owner e f) (J : ℕ) where
  cost : Fin s → ℝ
  joint : Fin J → ℝ
  otherSaving : Fin s → ℝ
  transfer : Fin s → Fin s → ℝ
  charge : Fin s → Fin J → ℝ
  mix : regular → Mix
  degree : ∀ i : regular, 0 < P.p i → (mix i).degree ≤ (mix i).K + 2 * (1 - P.p i)
  correction : ∀ i : regular,
    cost i + (∑ r, charge i r) + (∑ j, transfer i j) ≤ 116 - P.p i * (mix i).gain
  incoming : ∀ i : regular, P.p i * (mix i).requests ≤ ∑ j, transfer j i
  ticket : ∀ r, PricedBase (joint r) (∑ i, charge i r)
  other : ∀ i ∉ regular, cost i + (∑ r, charge i r) + (∑ j, transfer i j) ≤
    86 + 44 * otherSaving i + ∑ j, transfer j i

namespace Pricing
variable {P : RegularPlan owner e f} (D : Pricing P J)

/-- Regular credits are fixed by the dual masses, even though the actual
deterministic omission plan is integral. -/
def saving (i : Fin s) : ℝ :=
  if hi : i ∈ regular then 1 - P.p ⟨i,hi⟩ else D.otherSaving i

/-- Assemble a comparison ledger from the local formulas. -/
def ledger : Ledger s J where
  cost := D.cost
  joint := D.joint
  saving := D.saving
  transfer := D.transfer
  charge := D.charge
  regular := regular
  perSingle := by
    intro i
    by_cases hi : i ∈ regular
    · let a : regular := ⟨i,hi⟩
      have h := (D.mix a).per_single (P.p_bounds a).1 (P.p_bounds a).2 (D.degree a)
      rw [ite_eq_left hi, saving, dite_eq_left hi]
      change D.cost a + (∑ r, D.charge a r) + (∑ j, D.transfer a j) + 1/4 ≤
        86 + 44 * (1 - P.p a) + ∑ j, D.transfer j a
      linarith only [h, D.correction a, D.incoming a]
    · simpa [hi, saving] using D.other i hi
  perBase := fun r => (D.ticket r).bound

theorem saving_le :
    (∑ i, D.saving i) ≤ (P.omitted.card : ℝ) - P.bought.card +
      ∑ i : {i : Fin s // i ∉ regular}, D.otherSaving i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ regular)]
  have h₁ (i : regular) : D.saving i = 1 - P.p i := by simp [saving, i.property]
  have h₂ (i : {i : Fin s // i ∉ regular}) : D.saving i = D.otherSaving i := by
    simp [saving, i.property]
  simp_rw [h₁,h₂]
  rw [Subsingleton.elim (Subtype.fintype fun i => i ∈ regular) (Finset.Subtype.fintype regular)]
  exact add_le_add_left P.saving _

/-- Sum the pricing rules against the actual number of omitted unused
edges less the number of bought spokes. Transfers disappear from the result. -/
theorem total :
    (∑ i, D.cost i) + (∑ r, D.joint r) + (regular.card : ℝ) / 4 ≤
      86 * s + 14 * J + 44 * ((P.omitted.card : ℝ) - P.bought.card +
        ∑ i : {i : Fin s // i ∉ regular}, D.otherSaving i) := by
  have h := D.ledger.total
  change (∑ i, D.cost i) + (∑ r, D.joint r) + (regular.card : ℝ) / 4 ≤
    86 * s + 14 * J + 44 * ∑ i, D.saving i at h
  linarith only [h, D.saving_le]

end Pricing
end
end Tuza.Credits

import Tuza.RequestMerge

/-! # Savings from the restricted D′ substitutions (§19)

With an independent light bit the saving is exact on the full and the
fractional heads branches. The tails substitution needs no fresh bit. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y z : V}
  {e f r : Sym2 V} {side : Bool}

variable (h : IsFeasible (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x z side) (hz : z ≠ a)
include h D

theorem tails_saving (z : V) (side : Bool) (i : I) :
    charge (saveEvent b x a z e f side .tails i) = 11/2 := by
  have he : saveEvent b x a z e f side .tails i = take .tails i (overlap b x a e f) := by
    ext coin s c
    cases coin <;> simp [saveEvent, take, Policy.granted, Policy.tails]
  rw [he, charge_take]
  change Policy.tails.weight * mass (overlap b x a e f) = _
  rw [overlap_mass h D]
  norm_num [Policy.tails, Policy.weight]

include L hz

theorem heads_saving (hy : z ≠ y) (n : ℕ) (hn : n ≤ 72) (i : I) :
    charge (saveEvent b x a z e f side (.portion n hn) i) = (n : ℚ) / 16 := by
  have he : saveEvent b x a z e f side (.portion n hn) i =
      take (.portion n hn) i (quiet b x a z e f side) := by
    ext coin s c
    cases coin <;> simp [saveEvent, take, quiet, Policy.granted, Policy.portion]
  rw [he, charge_take]
  change (Policy.portion n hn).weight * mass (quiet b x a z e f side) = _
  rw [quiet_mass L h D hz hy]
  norm_num [Policy.portion, Policy.weight]
  ring

theorem tails_budget (q : Sym2 V) (i : I) :
    bill (merged b x a z e f q r side .tails i) ≤ 14 + 28 + 27/4 := by
  have hb := merged_bill h D L hz q r .tails i
  rw [tails_saving h D] at hb
  norm_num [Policy.tails, Policy.weight] at hb ⊢
  linarith only [hb]

/-- When the opposite end receives 12 for an 18-unit purchase it
contributes 6 itself. On full heads the joint saving is 4.5 units. -/
theorem full_budget (hy : z ≠ y) (q : Sym2 V) (i : I) :
    bill (merged b x a z e f q f side .fullHead i) - (18 - 12) ≤ 14 + 28 + 27/4 := by
  have hb := merged_bill h D L hz q f (.portion 72) i
  rw [heads_saving h D L hz hy] at hb
  unfold Policy.fullHead
  norm_num [Policy.portion, Policy.weight] at hb ⊢
  linarith only [hb]

/-- For the 12/18 split n = 48 this saves exactly 3 units.
The same substitution works on every smaller independent portion. -/
theorem portion_budget (hy : z ≠ y) (q : Sym2 V) (i : I) (n : ℕ) (hn : n ≤ 48) :
    bill (merged b x a z e f q r side (.portion n (by omega)) i) ≤ 14 + 28 + 27/4 := by
  have hb := merged_bill h D L hz q r (.portion n (by omega)) i
  rw [heads_saving h D L hz hy] at hb
  norm_num [Policy.portion, Policy.weight] at hb ⊢
  linarith only [hb, (show (n : ℚ) ≤ 48 by exact_mod_cast hn)]

omit h hz in
/-- A large-class recipient is ruled out automatically in the
coincident case by the second basic contact at the opposite demand. -/
theorem fresh_of_unique (ho : IsOptimal (triangles G) F)
    (hu : ∀ k, C.BasicKey f k → k = r) : z ≠ y := by
  rintro rfl
  have H : C.TicketUse b x z ∨ C.TicketUse x b z := by
    unfold Light at L
    split at L
    · exact .inr L
    exact .inl L
  obtain ⟨_, hE, hn, _⟩ := D.second_basic ho H
  exact hn (hu _ hE).symm

/-- Outcome of the local charge accounts. A positive transfer buys
coverage from the recipient. A negative transfer records the recipient's
own share of the actual purchases being combined here. -/
def Within (B : Purchase I V) (b x a z : V) (e f r : Sym2 V) (side : Bool)
    (P : Policy) (i : I) (fee : ℚ) :=
  bill B + fee ≤ 14 + 28 + 27/4 ∧
  ∀ coin s c, Duties (B coin s c) b x a z e f r side coin c (P.granted coin (s i))

theorem fresh_budget (hy : z ≠ y) (N : Neighbor) (i : I) :
    ∃ B : Purchase I V, Within B b x a z e f r side
      (if N = .priorityC false then Policy.fullHead else (restricted N).policy) i
      (if N = .priorityC false then -6 else (restricted N).transfer) := by
  classical
  obtain ⟨q, hq, hq'⟩ := D.common
  by_cases hn : N = .priorityC false
  · subst N
    simp only [↓reduceIte]
    exact ⟨_, by linarith only [full_budget h D L hz hy q i],
      merged_hits hq hq' (by simp : f ∈ ({e, f, r} : Finset _)) .fullHead i⟩
  simp only [hn, ↓reduceIte]
  rcases restricted_cases N with hc|rfl|hc|⟨k, hk, rfl, _⟩
  · exact ⟨_, ordinary_budget h D L hz N i hc, ordinary_hits N i⟩
  · exact ⟨_, by simpa [restricted, routine] using tails_budget h D L hz (r := r) q i,
      merged_hits hq hq' (by simp : r ∈ ({e, f, r} : Finset _)) .tails i⟩
  · exact (hn hc).elim
  exact ⟨_, by simpa [restricted, routine] using portion_budget h D L hz hy (r := r) q i k hk,
    merged_hits hq hq' (by simp : r ∈ ({e, f, r} : Finset _)) _ i⟩

end
end Tuza.Requests

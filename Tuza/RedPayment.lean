import Tuza.ReserveBits
import Tuza.CreditsPrices

/-! # Common red payments in §§14 and 23

A short shared list buys the red on the union of the activations.
For three or more participating fans the cheaper proof of locality
is to buy it on every agreement of the two endpoints.
-/
namespace Tuza.Cut
open Finset Sym2 Credits
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {a b u v t : V}
  {G : SimpleGraph V} {S : Finset V}

variable {r : Sym2 V} {A : Finset V} {c : V → Bool}

def redPayment (r : Sym2 V) (A : Finset V) (full : Bool) (c : V → Bool) : Finset (Sym2 V) :=
  if same c r = true ∧ (full = true ∨ ∃ v ∈ A, ∃ p ∈ r, c v ≠ c p) then {r} else ∅

theorem red_hit (full : Bool) (hr : same c r = true) (hv : v ∈ A)
    (ha : a ∈ r) (hd : c v ≠ c a) : r ∈ redPayment r A full c := by
  rw [redPayment,ite_eq_left (And.intro hr (Or.inr ⟨v,hv,a,ha,hd⟩))]
  simp

theorem red_cost (hg : r ∈ G.edgeSet) (hA : ∀ p ∈ r, p ∉ A) (full : Bool) :
    (𝔼 c, ((redPayment r A full c).card : ℚ)) =
      (if full then 1 else 1 - halfPow A.card) / 2 := by
  cases full
  case true =>
    simp only [↓reduceIte]
    rw [← edge_half (G := G) (e := r) hg true]
    apply expect_congr rfl
    intro x _
    simp only [redPayment,true_or,and_true]
    split <;> simp
  induction r using Sym2.ind with | h x y =>
    have eq := activation (show G.Adj x y from hg) true (fun _ a _ => !a)
      A (hA x (by simp)) (hA y (by simp))
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [← eq]
    apply expect_congr rfl
    intro d _
    have iff : (same d s(x,y) = true ∧
        (false = true ∨ ∃ v ∈ A, ∃ p ∈ s(x,y), d v ≠ d p)) ↔
        (same d s(x,y) = true ∧ ∃ v ∈ A, d v = !d x) := by
      have bitiff (a b : Bool) : a ≠ b ↔ a = !b := by cases a <;> cases b <;> decide
      by_cases hs : d x = d y
      · simp [hs,bitiff]
      simp [hs]
    simp only [redPayment,iff]
    split <;> simp

theorem red_group (hg : r ∈ G.edgeSet) (hA : ∀ p ∈ r, p ∉ A)
    {n : ℕ} (hn : 2 ≤ n) (hc : A.card ≤ 2*n) :
    116 * (𝔼 c, ((redPayment r A (decide (3 ≤ n)) c).card : ℚ)) ≤ 28 * n := by
  rw [red_cost hg hA]
  simp only [decide_eq_true_eq]
  have h := repeated_red n A.card hn hc
  split_ifs at * <;> linarith

end
end Tuza.Cut

import Tuza.Graph
import Tuza.Books
import Tuza.Signs

/-!
# The two-cover comparison (§§12, 22 and 23)

This file gives sufficient conditions, including the cover witnesses. It does
not assume that the required covers exist for all graphs. Costs in a ledger
are in units of 1/116 of a purchase, except that deterministic savings are
entered as numbers of edges. The index sets may be empty.
-/
namespace Tuza
open Finset
open scoped BigOperators
noncomputable section

structure Ledger (s J : ℕ) where
  cost : Fin s → ℝ
  joint : Fin J → ℝ
  saving : Fin s → ℝ
  transfer : Fin s → Fin s → ℝ
  charge : Fin s → Fin J → ℝ
  regular : Finset (Fin s)
  perSingle : ∀ i, cost i + (∑ r, charge i r) + (∑ j, transfer i j) +
    (if i ∈ regular then (1 : ℝ) / 4 else 0) ≤
    86 + 44 * saving i + ∑ j, transfer j i
  perBase : ∀ r, joint r ≤ 14 + ∑ i, charge i r

/-- Combining charges uses one ticket per released base. A transfer
has zero net effect even when a single both pays and receives. -/
theorem Ledger.total {s J : ℕ} (L : Ledger s J) :
    (∑ i, L.cost i) + (∑ r, L.joint r) + (L.regular.card : ℝ) / 4 ≤
      86 * s + 14 * J + 44 * ∑ i, L.saving i := by
  have hi := sum_le_sum (s := univ) (fun i _ => L.perSingle i)
  have hr := sum_le_sum (s := univ) (fun r _ => L.perBase r)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← sum_filter] at hi
  rw [sum_add_distrib, sum_comm (f := fun r i => L.charge i r)] at hr
  rw [sum_comm (f := fun i j => L.transfer i j)] at hi
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, filter_mem_eq_inter,
    univ_inter] at hi hr
  linarith

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)} {F : GroupFamily E}

/-- A bill is accompanied by the actual purchased set and its covering proof. -/
structure PaidCover (H : Finset (Finset E)) where
  edges : Finset E
  covers : IsCover H edges
  bill : ℝ
  pays : (edges.card : ℝ) ≤ bill

theorem PaidCover.lower (B : PaidCover H) : (tau H : ℝ) ≤ B.bill :=
  (Nat.cast_le.mpr B.covers.tau_le).trans B.pays

/-- A finite auxiliary sample space and the independent fair cut bits. -/
def meanBill {a m : ℕ} (b : Fin (a+1) → Signs.Cube m → PaidCover H) : ℝ :=
  𝔼 i, 𝔼 x, (b i x).bill

theorem meanBill_lower {a m : ℕ} (b : Fin (a+1) → Signs.Cube m → PaidCover H) :
    (tau H : ℝ) ≤ meanBill b :=
  le_expect univ_nonempty fun i _ => le_expect univ_nonempty fun x _ => (b i x).lower

def singleCount (F : GroupFamily E) : ℕ := F.card - (books F).card

omit [DecidableEq E] in
theorem singleCount_add (F : GroupFamily E) : singleCount F + (books F).card = F.card :=
  Nat.sub_add_cancel (card_filter_le _ _)

/-- The hypotheses that have to be established by the constructions.
The rows bound the bills of actual covers, before the averaging argument. -/
structure Comparison (H : Finset (Finset E)) (F : GroupFamily E) where
  optimal : IsOptimal H F
  D : ℕ
  J : ℕ
  k : ℕ
  supplement : D ≤ J + k
  ledger : Ledger (singleCount F) J
  deterministic : PaidCover H
  det_bound : deterministic.bill ≤ 3 * (F.card : ℝ) - 2 * (books F).card +
    D + 6 * ((nu H - F.card : ℕ) : ℝ) - ∑ i, ledger.saving i
  aux : ℕ
  m : ℕ
  heads : Fin (aux+1) → Signs.Cube m → PaidCover H
  tails : Fin (aux+1) → Signs.Cube m → PaidCover H
  cut_bound : 72 * meanBill heads + 44 * meanBill tails ≤
    348 * ((books F).card : ℝ) + 174 * singleCount F - 58 * J - 44 * k +
    (∑ i, ledger.cost i) + ∑ r, ledger.joint r

namespace Comparison

variable (C : Comparison H F)

def extra : ℝ := 11 / 2 * ((C.J : ℝ) + C.k - C.D) + (C.ledger.regular.card : ℝ) / 32

theorem extra_nonneg : 0 ≤ C.extra := by
  have h : (C.D : ℝ) ≤ C.J + (C.k : ℝ) := by exact_mod_cast C.supplement
  unfold extra
  have := sub_nonneg.mpr h
  positivity

/-- Keep all three improvements, before specializing the gain on heads. -/
theorem weighted (h3 : TripleSystem H) {gain : ℝ}
    (hg : (tau H : ℝ) + gain ≤ meanBill C.heads) :
    20 * (tau H : ℝ) + 16 * ((nu H - F.card : ℕ) : ℝ) + C.extra + 9 * gain ≤
      49 * (nu H : ℝ) := by
  have hn : ((nu H - F.card : ℕ) : ℝ) + F.card = (nu H : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (C.optimal.feasible.card_le_nu h3)
  have hs : (singleCount F : ℝ) + (books F).card = (F.card : ℝ) := by
    exact_mod_cast singleCount_add F
  unfold extra
  linarith only [hn, hs, hg, C.deterministic.lower, C.det_bound, C.ledger.total,
    C.cut_bound, meanBill_lower C.tails]

include C in
theorem deficit (h3 : TripleSystem H) :
    20 * tau H + 16 * (nu H - F.card) ≤ 49 * nu H := by
  have h := C.weighted h3 (gain := 0) (by simpa using meanBill_lower C.heads)
  have hh : 20 * (tau H : ℝ) + 16 * ((nu H - F.card : ℕ) : ℝ) ≤ 49 * (nu H : ℝ) := by
    linarith only [h, C.extra_nonneg]
  exact_mod_cast hh

end Comparison

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem bound49_of_comparison {G : SimpleGraph V} {F : GroupFamily (Sym2 V)}
    (h : Comparison (triangles G) F) : Bound49 G := by
  unfold Bound49 coveringNumber packingNumber
  have := h.deficit (triangles_triple G)
  omega

end
end Tuza

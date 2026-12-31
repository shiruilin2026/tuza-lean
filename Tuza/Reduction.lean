import Tuza.Omissions
import Tuza.Spread

/-!
# Reduction of Theorem 1.1 without the six-edge lemma

The seven-edge theorem suffices for the coefficient 49/20. It leaves 84
units of deficit in the inequality scaled by 160. For the full saving of 128
units, the original comparison is available with its geometric hypothesis.
-/
namespace Tuza
open Finset Sym2
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)}

namespace Program
variable (P : Program G F)

def headMean : ℝ := meanBill (fun i x => (P.head i x).result)
def tailMean : ℝ := meanBill (fun i x => (P.tail i x).result)

theorem cut_row :
    72 * P.headMean + 44 * P.tailMean ≤
    348 * ((books F).card : ℝ) + 174 * singleCount F - 58 * P.released.card - 44 * P.k +
    (∑ i, P.ledger.cost i) + ∑ r, P.ledger.joint r := by
  unfold headMean tailMean
  rw [bill_split,bill_split]
  linarith only [initial_mean P.released_sub P.initial,P.charges.funded]

theorem det_row :
    (coveringNumber G : ℝ) ≤ 3 * (F.card : ℝ) - 2 * (books F).card +
      (supplement G F).card + 7 * ((packingNumber G - F.card : ℕ) : ℝ) -
      ∑ s, P.ledger.saving s := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (P.repairs.seven P.optimal)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hh
  linarith only [hh,P.savings]

theorem weighted {gain : ℝ} (hg : (coveringNumber G : ℝ) + gain ≤ P.headMean) :
    160 * (coveringNumber G : ℝ) + 84 * ((packingNumber G - F.card : ℕ) : ℝ) +
      44 * ((P.released.card : ℝ) + P.k - (supplement G F).card) +
      (P.ledger.regular.card : ℝ) / 4 + 72 * gain ≤ 392 * (packingNumber G : ℝ) := by
  have hn : ((packingNumber G - F.card : ℕ) : ℝ) + F.card = (packingNumber G : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (P.optimal.feasible.card_le_nu (triangles_triple G))
  have hs : (singleCount F : ℝ) + (books F).card = (F.card : ℝ) := by
    exact_mod_cast singleCount_add F
  have ht : (coveringNumber G : ℝ) ≤ P.tailMean :=
    meanBill_lower (fun i x => (P.tail i x).result)
  linarith only [hn,hs,hg,ht,P.cut_row,P.det_row,P.ledger.total]

include P in
theorem deficit :
    40 * coveringNumber G + 21 * (packingNumber G - F.card) ≤ 98 * packingNumber G := by
  have hh : (coveringNumber G : ℝ) ≤ P.headMean :=
    meanBill_lower (fun i x => (P.head i x).result)
  have hd : ((supplement G F).card : ℝ) ≤ P.released.card + (P.k : ℝ) := by
    exact_mod_cast P.count
  have hw := P.weighted (gain := 0) (by simpa only [add_zero] using hh)
  have hi : 40 * (coveringNumber G : ℝ) + 21 * ((packingNumber G - F.card : ℕ) : ℝ) ≤
      98 * (packingNumber G : ℝ) := by
    linarith only [hd,hw,Nat.cast_nonneg (α := ℝ) P.ledger.regular.card]
  exact_mod_cast hi

include P in
theorem bound : Bound49 G := by
  have := P.deficit
  unfold Bound49
  omega

end Program

theorem HasProgram.bound (hp : HasProgram G) : Bound49 G := by
  obtain ⟨F,⟨P⟩⟩ := hp
  exact P.bound

/-- Sufficient condition for the general result. The antecedent is open. -/
theorem reduction (build : ∀ G : SimpleGraph V, HasProgram G) (G : SimpleGraph V) :
    20 * coveringNumber G ≤ 49 * packingNumber G := (build G).bound

end
end Tuza

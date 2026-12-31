import Tuza.UnsharedFineNumbers

/-! # Suppressing unnecessary purchases on tails -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace TicketPortfolio
variable {D : Tickets.Tests V} (P : C.TicketPortfolio D)

def fine : C.MarkBuy := fun b _ c =>
  if b = false ∧ P.Z = ∅ ∧ P.I = ∅ then ∅ else P.edges b c

theorem fine_subset (b σ c) : P.fine b σ c ⊆ P.edges b c := by
  unfold fine
  split
  · exact empty_subset _
  exact Subset.refl _

theorem fine_le : markBill (C := C) P.fine ≤ P.outlay := by
  unfold markBill outlay
  refine add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ => ?_) (by norm_num))
    (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ => ?_) (by norm_num))
  all_goals
    rw [← Fintype.expect_const (ι := C.B → Fin 3) (((P.edges _ c).card : ℚ))]
    exact expect_le_expect fun σ _ => Nat.cast_le.mpr (card_le_card (P.fine_subset _ σ _))

theorem fine_many (hc : 9 ≤ P.count) (hz : P.Z = ∅) (hi : P.I = ∅) :
    markBill (C := C) P.fine = 36 := by
  have hh : (𝔼 c, ((P.edges true c).card : ℚ)) = 1/2 := by
    rw [← D.crossing_mass]
    refine expect_congr rfl fun c _ => ?_
    by_cases h : D.cross c <;> simp [edges,event,hc,h]
  norm_num [markBill,fine,hz,hi,hh]

include h

theorem fine_outlay (hl : P.L = ∅) (hp : Disjoint P.I P.paired) :
    markBill (C := C) P.fine + 1/4 * P.B.card + 29/32 * P.M.card ≤ 14 + P.gross := by
  by_cases hM : P.M.card = 0
  · rw [hM,Nat.cast_zero,mul_zero,add_zero]
    exact (add_le_add P.fine_le le_rfl).trans (P.light_outlay h hl hp)
  have hm : 1 ≤ P.M.card := by omega
  have he := P.account
  rw [P.no_debit hl hp,add_zero] at he
  have hq := P.fine_le.trans he.le
  unfold gross contribution
  rw [hl,card_empty]
  by_cases hc : 9 ≤ P.count
  · rw [select,ite_eq_left hc,many,D.crossing_mass] at hq
    have hh : (9:ℚ) ≤ P.Z.card + P.I.card + P.M.card + P.B.card := by
      unfold count at hc
      rw [hl,card_empty,add_zero] at hc
      exact_mod_cast hc
    unfold Credits.C
    push_cast
    by_cases hz : P.Z.card + P.I.card = 0
    · have hh' := P.fine_many hc (card_eq_zero.mp (by omega)) (card_eq_zero.mp (by omega))
      linarith only [hh,hh',Nat.cast_nonneg (α := ℚ) P.Z.card,Nat.cast_nonneg (α := ℚ) P.I.card,
        Nat.cast_nonneg (α := ℚ) P.B.card]
    have hz' : (1:ℚ) ≤ P.Z.card + P.I.card := by exact_mod_cast (show 1 ≤ P.Z.card + P.I.card by omega)
    linarith only [hh,hq,hz',Nat.cast_nonneg (α := ℚ) P.I.card,Nat.cast_nonneg (α := ℚ) P.B.card]
  have hu := hq.trans (P.reduced_price h hl hp hc)
  by_cases hi : P.I.card = 0
  · rw [hi,add_zero] at hu
    have hz := Credits.fine_only P.Z.card P.M.card P.B.card hm
    simp only [Credits.lightDrop,card_eq_zero,nonempty_iff_ne_empty,ne_eq,ite_not] at hz hu
    rw [hi,Nat.cast_zero]
    linarith only [hu,hz]
  have hz := Credits.fine_free P.Z.card P.I.card P.M.card P.B.card (by omega) hm
  split at hu
  · linarith only [hu,hz,Credits.halfPow_nonneg
      (P.Z.card + P.I.card + P.M.card + P.B.card + 2)]
  linarith only [hu,hz]

end TicketPortfolio
end
end Tuza.ColorPlan

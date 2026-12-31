import Tuza.LightNumbers

/-! # Light purchasers cost 6.5 units when no reciprocal or paired mode is used -/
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

theorem no_pair (hp : Disjoint P.I P.paired) : ¬ P.pairedMode := by
  rintro ⟨_,_,hn,_,hs⟩
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
  exact disjoint_left.mp hp ha (hs ha)

theorem no_debit (hl : P.L = ∅) (hp : Disjoint P.I P.paired) : P.localDebit = 0 := by
  have hr : ¬ P.rebate := by
    intro h
    have hh := h.2.2.2.1.1
    simp [hl] at hh
  simp [localDebit,P.no_pair hp,hr]

include h
theorem reduced_price (hl : P.L = ∅) (hp : Disjoint P.I P.paired) (hc : ¬ 9 ≤ P.count) :
    P.select.1 ≤ Credits.collective (P.Z.card + P.I.card) 0 P.M.card P.B.card -
      (if P.Z.Nonempty then 58 * Credits.halfPow
        (P.Z.card + P.I.card + P.M.card + P.B.card + 2) else 0) := by
  have hu := P.group.with_collective h P.extra P.separate
  rw [card_union_of_disjoint P.distinct,show P.L.card = 0 by simp [hl]] at hu
  rw [select,ite_eq_right hc]
  by_cases hz : P.Z.Nonempty
  · rw [dite_eq_left hz,ite_eq_left hz]
    let a := hz.choose
    let R := P.L ∪ P.M ∪ P.B ∪ (P.Z ∪ P.I)
    have hr (u) (hu : u ∈ R) : C.UseOn D u := by
      rcases mem_union.mp hu with hu|hu
      · rcases mem_union.mp hu with hu|hu
        · exact (P.group.probe _ hu).use
        exact (P.group.light _ hu).use
      exact (P.extra _ hu).use
    have ha' : a ∈ P.Z ∪ P.I := mem_union_left _ hz.choose_spec
    have hs : P.L ∪ P.M ⊆ R := Subset.trans subset_union_left subset_union_left
    have hb : (P.Z ∪ P.I) ∪ P.B ⊆ R := union_subset subset_union_right
      (Subset.trans subset_union_right subset_union_left)
    have hn : a ∉ P.L ∪ P.M := fun hm =>
      disjoint_left.mp P.separate (mem_union_left _ hm) ha'
    have hj := D.drop ((P.mixed a hz.choose_spec).ready h hr (mem_union_right _ ha'))
      (P.T a) hs hb hn ha'
    have he : R.card = P.Z.card + P.I.card + P.M.card + P.B.card := by
      unfold R
      rw [card_union_of_disjoint P.separate,card_union_of_disjoint P.distinct,
        card_union_of_disjoint P.group.separate,card_union_of_disjoint P.group.split,hl,card_empty]
      omega
    rw [he] at hj
    exact hj.trans (sub_le_sub hu le_rfl)
  rw [dite_eq_right hz,ite_eq_right hz,sub_zero]
  have he := not_nonempty_iff_eq_empty.mp hz
  rw [show P.Z ∪ P.I = P.I by rw [he,empty_union]] at hu
  by_cases hi : P.I = ∅
  · have hn : ¬ P.exceptional := by simp [exceptional,hl]
    rw [hi] at hu
    rw [ite_eq_left hi,basic,ite_eq_right (fun hh => hn hh.1),hi]
    exact hu
  rw [ite_eq_right hi,ite_eq_right (fun hh => P.no_pair hp ⟨hc,hz,hi,hh⟩)]
  exact hu

theorem light_outlay (hl : P.L = ∅) (hp : Disjoint P.I P.paired) :
    P.outlay + 1/4 * P.B.card ≤ 14 + P.gross := by
  have he := P.account
  rw [P.no_debit hl hp,add_zero] at he
  rw [he]
  by_cases hB : P.B.card = 0
  · rw [hB,Nat.cast_zero,mul_zero,add_zero]
    linarith only [P.ticket h,P.receipt,P.allowance_nonneg]
  have hb : 1 ≤ P.B.card := by omega
  unfold gross contribution
  rw [hl,card_empty]
  by_cases hc : 9 ≤ P.count
  · rw [select,ite_eq_left hc,many,D.crossing_mass]
    have hh : (9:ℚ) ≤ P.Z.card + P.I.card + P.M.card + P.B.card := by
      unfold count at hc
      rw [hl,card_empty,add_zero] at hc
      exact_mod_cast hc
    unfold Credits.C
    push_cast
    linarith only [hh,Nat.cast_nonneg (α := ℚ) P.Z.card,Nat.cast_nonneg (α := ℚ) P.I.card,
      Nat.cast_nonneg (α := ℚ) P.B.card]
  have hu := P.reduced_price h hl hp hc
  by_cases hi : P.I.card = 0
  · rw [hi,add_zero] at hu
    have hz := Credits.light_only P.Z.card P.M.card P.B.card hb
    simp only [Credits.lightDrop,card_eq_zero,nonempty_iff_ne_empty,ne_eq,ite_not] at hz hu
    rw [hi,Nat.cast_zero]
    linarith only [hu,hz]
  have hz := Credits.light_free P.Z.card P.I.card P.M.card P.B.card (by omega) hb
  split at hu
  · linarith only [hu,hz,Credits.halfPow_nonneg
      (P.Z.card + P.I.card + P.M.card + P.B.card + 2)]
  linarith only [hu,hz]

end TicketPortfolio
end
end Tuza.ColorPlan

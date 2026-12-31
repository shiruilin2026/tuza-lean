import Tuza.Draft19Budget
/-! ## The actual register with only the canceled bases removed -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}

namespace Affected
variable (A : R.Affected Y Q)
variable (D : R.A.Reserve)
open Credits (bit)

def take (b : Bool) (c : V → Bool) :=
  A.other.biUnion fun i => (R.A.portfolio h.feasible D i).edges b c

def finish (U : C.MarkBuy) : C.MarkBuy :=
  let G := R.A.register h.feasible D
  fun b σ c => (if b then (U b σ c \ G.remove c) ∪ G.insertSpokes c else U b σ c) ∪ A.take D b c

def bill : C.MarkTally := fun b _ c =>
  ∑ i ∈ A.other, if b then ((R.A.portfolio h.feasible D i).increment c : ℝ)
    else ((R.A.portfolio h.feasible D i).edges false c).card

theorem mean : C.tallyWeight (A.bill D) = ((∑ i ∈ A.other, net D i : ℚ) : ℝ) := by
  have he (i : C.release) := congrArg (fun f : (V → Bool) → ℚ => 𝔼 c, f c)
    (funext ((R.A.portfolio h.feasible D i).increment_eq h))
  simp only [tallyWeight,bill,ite_true,Bool.false_eq_true,ite_false,Fintype.expect_const,
    expect_sum_comm,mul_sum,←sum_add_distrib,Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  have hh := he i
  rw [expect_add_distrib] at hh
  unfold net TicketPortfolio.outlay Tickets.mass
  rw [←hh]
  simp [Fintype.expect_eq_sum_div_card]
  ring

theorem bound {x : C.MarkTally} {d : ℕ} {n : ℝ} (hx : C.MarkBound U x d n)
    (hr : R.A.ready18 h.feasible D U) :
    C.MarkBound (A.finish D U) (fun b σ c => x b σ c + A.bill D b σ c)
      (max d 19) (n + A.other.card) := by
  let G := R.A.register h.feasible D
  refine ⟨?_,fun σ => (hx.terms σ).add ?_⟩
  · rintro (_|_) σ c
    · have he : ((A.take D false c).card : ℝ) ≤ A.bill D false σ c := by
        simp only [bill,Bool.false_eq_true,ite_false,←Nat.cast_sum]
        exact_mod_cast (show (A.take D false c).card ≤
          ∑ i ∈ A.other, ((R.A.portfolio h.feasible D i).edges false c).card from card_biUnion_le)
      exact (Nat.cast_le.mpr (card_union_le (U false σ c) (A.take D false c))).trans
        (by rw [Nat.cast_add];exact add_le_add (hx.upper _ _ _) he)
    have hh : ((A.finish D U true σ c).card : ℚ) ≤ (U true σ c).card +
        ∑ i ∈ A.other, ((G.portfolio i).increment c : ℚ) := by
      have hm : ((U true σ c \ G.remove c).card : ℚ) + (G.remove c).card = (U true σ c).card :=
        by exact_mod_cast card_sdiff_add_card_eq_card (hr σ c)
      rw [G.remove_card h (R.A.unique h.feasible D R.separate)] at hm
      have hi := G.insert_card h c
      have ht : ((A.finish D U true σ c).card : ℚ) ≤
          (↑(U true σ c \ G.remove c).card + (G.insertSpokes c).card : ℚ) +
          ∑ i ∈ A.other, (((G.portfolio i).edges true c).card : ℚ) := by
        rw [←Nat.cast_sum]
        exact_mod_cast (card_union_le ((U true σ c \ G.remove c) ∪ G.insertSpokes c) (A.take D true c)).trans (Nat.add_le_add (card_union_le _ _)
          (show (A.take D true c).card ≤ ∑ i ∈ A.other, ((G.portfolio i).edges true c).card
            from card_biUnion_le))
      have he := sum_le_sum (s := A.other) fun i _ => ((G.portfolio i).increment_eq h c).ge
      rw [sum_add_distrib] at he
      have hb : (∑ i ∈ A.other, bit ((G.portfolio i).switch c)) ≤
          ∑ i, bit ((G.portfolio i).switch c) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold bit;split <;> norm_num)
      linarith only [hm,hi,ht,he,hb]
    have hu := (Rat.cast_le (K := ℝ)).mpr hh
    simp only [Rat.cast_natCast,Rat.cast_add,Rat.cast_sum] at hu
    exact hu.trans (add_le_add (hx.upper _ _ _) le_rfl)
  have ht := Cut.IntegerBill.list A.other
    (fun i c => (((G.portfolio i).increment (Cut.color c)) : ℝ))
    (fun i _ => Cut.IntegerBill.natural (G.portfolio i).increment_reads)
  rw [mul_one] at ht
  exact ht

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch

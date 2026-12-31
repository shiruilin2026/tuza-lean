import Tuza.Draft22Conclusion

/-! # Theorem 1.1 and the savings of §23

The parameter d below bounds the number of bits in a summand.
The paper's deficit d is written as deficit (triangles G).
The comparison keeps all the surplus z from §22 up to the final division
by eight. Neither constant depends on the graph or its auxiliary choices.
-/
namespace Tuza
open Finset Components Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B F : GroupFamily (Sym2 V)} {d : ℕ} {L z : ℝ}

theorem draft23_constants (d : ℕ) (L : ℝ) :
    0 < 9 * eta d ∧ 0 < spreadConstant d L ∧
    9 * eta d = 9 / ((3 : ℝ)^d * Real.sqrt (2^(d+1))) ∧
    spreadConstant d L = 9 / (32 * max 1 (L * d * 2^d) * (3 : ℝ)^(3*d)) := by
  refine ⟨mul_pos (by norm_num) (eta_pos d), spreadConstant_pos d L,?_,?_⟩
  · rw [eta,pow_succ,Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)^d)]
    ring
  rw [spreadConstant,Spread.rate,Spread.budget]
  ring

/-- The comparison and its support use the same normalized optimum. -/
structure DraftResults (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (d : ℕ) (L z : ℝ) :
    Prop where
  optimal : IsOptimal (triangles G) F
  bills : LocalBills23 G F d L z
  retained : 0 ≤ z

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card) (hi : C.DistinctInputs)
    (K : C.BlockKit) (X : C.RegularIndex) (P : X.Plans)

include N hb hm hr hi in
theorem draft23 (ha : ∃ A : X.Balanced K P,
    Cut.IntegerBill d (L * packingNumber G) (fun x => A.rule.count true (Cut.color x))) :
    DraftResults G (B ∪ O) (max 2 d) (6 + L) (retained22 O B X) := by
  obtain ⟨A,hl⟩ := ha
  exact ⟨N.optimal,N.local_bills23 hb hm hi K X P A hl,N.retained22_nonneg hr X⟩

end NormalBlocks

namespace DraftResults
variable (H : DraftResults G F d L z)
include H

/-- This is the strengthened inequality at the end of §22. -/
theorem target :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G :=
  H.bills.target H.retained

theorem main : Bound49 G :=
  (Nat.le_add_right _ _).trans H.target

theorem theorem11 : (coveringNumber G : ℝ) ≤ 49/20 * packingNumber G := by
  have ht : 20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) := by
    exact_mod_cast (show 20 * coveringNumber G ≤ 49 * packingNumber G from H.main)
  linarith only [ht]

theorem combined :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) + z/8 +
      max (9 * eta d * Real.sqrt (packingNumber G))
        (spreadConstant d L * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) :=
  H.bills.combined H.optimal H.retained

/-- Theorem 23.3 with c = 9η. -/
theorem root :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - 9 * eta d * Real.sqrt (packingNumber G) := by
  have ht := H.combined
  rw [←max_add_add_left] at ht
  linarith only [(max_le_iff.mp ht).1,H.retained]

theorem strict (hn : 0 < packingNumber G) :
    20 * coveringNumber G + 16 * deficit (triangles G) + 1 ≤ 49 * packingNumber G := by
  have hp : 0 < 9 * eta d * Real.sqrt (packingNumber G) :=
    mul_pos (draft23_constants d L).1 (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have ht : 20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) <
      49 * (packingNumber G : ℝ) := by linarith only [H.root,hp]
  exact Nat.succ_le_of_lt (by exact_mod_cast ht)

/-- Corollary 23.5. This also holds for packing number zero. -/
theorem spread :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) - spreadConstant d L * supportRadius G F := by
  have ht := H.combined
  rw [←max_add_add_left] at ht
  linarith only [(max_le_iff.mp ht).2,H.retained]

theorem degree [DecidableRel G.Adj] :
    (coveringNumber G : ℝ) ≤
      (49 / 20 - spreadConstant d L / (80 * G.maxDegree)) * packingNumber G := by
  by_cases hn : 0 < packingNumber G
  case neg =>
    have h := H.target
    simp [show packingNumber G = 0 by omega,show coveringNumber G = 0 by omega]
  have hp := H.optimal.packing_le_degree
  have hdeg : 0 < G.maxDegree := by
    by_contra! hzero
    rw [show G.maxDegree = 0 by omega,mul_zero] at hp
    omega
  have hd : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hdeg
  have hp' : (packingNumber G : ℝ) ≤ 4 * supportRadius G F * (G.maxDegree : ℝ) :=
    by exact_mod_cast hp
  have hs : spreadConstant d L / (80 * G.maxDegree) * packingNumber G ≤
      spreadConstant d L * supportRadius G F / 20 := by
    calc
      _ ≤ spreadConstant d L / (80 * G.maxDegree) *
          (4 * supportRadius G F * (G.maxDegree : ℝ)) :=
        mul_le_mul_of_nonneg_left hp' (div_nonneg (spreadConstant_pos d L).le (by positivity))
      _ = _ := by field_simp; ring
  rw [sub_mul]
  linarith only [hs,H.spread,Nat.cast_nonneg (α := ℝ) (deficit (triangles G))]

end DraftResults

/-- The last display in §23, including the two separate terms
from the supplement comparison and the nonclosed regular singles. -/
theorem draft23_display {C : ColorPlan G (B ∪ O)} (X : C.RegularIndex)
    (H : DraftResults G (B ∪ O) d L (NormalBlocks.retained22 O B X)) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) -
      11/2 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card) -
      (X.sites.card : ℝ)/32 -
      max (9 * eta d * Real.sqrt (packingNumber G))
        (spreadConstant d L * supportRadius G (B ∪ O)) := by
  have hh := H.combined
  unfold NormalBlocks.retained22 at hh
  linarith only [hh]

end
end Tuza

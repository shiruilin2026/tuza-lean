import Tuza.Unified18Count
import Tuza.Joint18Payment

/-! # Discharging exactly the paired requests on the §20 sheet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (h : IsOptimal (triangles G) F)
    (A : C.TicketSheet (J ⊕ B.lights)) {ι : Type*} [Fintype ι]

/-- We charge the cardinality of the complete weak service only once,
then add the actual sum of the local integer charges for all pairs.
In particular the number of base terms is included in the packing term. -/
theorem joint (H : A.NoBoth) (P : A.Pairing ι) :
    ∃ (Y : Order V → C.MarkBuy) (t : Order V → C.MarkTally),
      (∀ π, C.MarkBound (Y π) (t π) 21 (packingNumber G + 3 * Fintype.card ι)) ∧
      (𝔼 π, C.tallyWeight (t π)) + ((∑ j ∈ A.unpairedRows, A.unpairedRate j : ℚ) : ℝ) ≤
        (((𝔼 π, markBill (C := C) (B.shared h A A.plain (blank C) π)) +
          (A.register h.feasible A.plain).individuals +
          (A.register h.feasible A.plain).allowance : ℚ) : ℝ) ∧
      (∀ π b σ c, B.shared h A A.plain (blank C) π b σ c ⊆ Y π b σ c) ∧
      (∀ π b σ c i, ¬K.secured b σ c (P.request i) → ¬Disjoint (P.request i) (Y π b σ c)) ∧
      ∀ π b σ c, ∀ j ∈ A.primes, ¬K.secured b σ c (A.row j).contact →
        ¬Disjoint (A.row j).contact (Y π b σ c) := by
  obtain ⟨Z,hZ⟩ := P.grouped A.plain h
  let X := B.shared h A A.plain (blank C)
  let t := fun π b σ c => ((X π b σ c).card : ℝ) + Z.amount b σ c
  refine ⟨fun π b σ c => X π b σ c ∪ Z.edges b σ c,t,?_,?_,
    fun _ _ _ _ => subset_union_left,?_,?_⟩
  · intro π
    refine ((B.blank_bound h A H π).union Z.bound).relax (by decide) (add_le_add le_rfl ?_)
    exact_mod_cast hZ.terms
  · have he : (𝔼 π, C.tallyWeight (t π)) =
        ((𝔼 π, markBill (C := C) (X π) : ℚ) : ℝ) + C.tallyWeight Z.amount := by
      have hh (π) : C.tallyWeight (t π) =
          (markBill (C := C) (X π) : ℝ) + C.tallyWeight Z.amount :=
        (C.tally_add (fun b σ c => (X π b σ c).card) Z.amount).trans
          (congrArg (· + C.tallyWeight Z.amount) (C.tally_exact _))
      simp only [hh,expect_add_distrib,Fintype.expect_const]
      simp [Fintype.expect_eq_sum_div_card]
    have hb := (Rat.cast_le (K := ℝ)).mpr
      ((add_le_add hZ.price le_rfl).trans (A.row_cap h.feasible A.plain))
    rw [he,Rat.cast_add,Rat.cast_add]
    simp only [Rat.cast_add] at hb
    unfold X
    linarith only [Z.paid,hb]
  · intro π b σ c i hn hd
    exact hZ.request i b σ c (P.joint_of_missed h.feasible i hn)
      (hd.mono_right subset_union_right)
  intro π b σ c j hj hn hd
  exact hZ.active j hj b σ c ((A.row j).activated h.feasible hn)
    (hd.mono_right (union_subset_union
      ((A.keeps h A.plain (blank C π) b σ c).trans subset_union_left) (Subset.refl _)))

end WeakBatch

end
end Tuza.ColorPlan


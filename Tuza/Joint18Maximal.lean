import Tuza.Joint18Install

/-! # Paying the maximal D′ matching without an input matching or source geometry -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

include h
/-- All and only duplicated requests are settled in pairs. Every actual exterior
base is covered. The unpaid short requests are left with their own stated
tariffs, so that a subsequent settlement can use these exact sums. -/
theorem purchase :
    ∃ (Y : C.MarkBuy) (t : C.MarkTally) (tariff : J → ℚ),
      C.MarkBound Y t 21 (C.release.card + 3 * B.pairs.card) ∧
      (∀ i, tariff i = 43/4 ∨ tariff i = 12) ∧
      C.tallyWeight t + ((∑ i ∈ B.singlesLeft, tariff i : ℚ) : ℝ) ≤
        14 * C.release.card + 28 * Fintype.card J ∧
      (∀ (K : C.BlockKit) b σ c i, B.request i ∈ B.pairs →
        ¬K.secured b σ c (B.request i) → ¬Disjoint (B.request i) (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (B.contact i) →
        ¬Disjoint (B.contact i) (Y b σ c) := by
  obtain ⟨A,ha⟩ := B.sheet h
  obtain ⟨P,hp,_⟩ := B.install h A id Function.injective_id (by simp [ha])
    (fun j _ => ⟨j,rfl⟩)
  have hn (j) : (A.row j).role ≠ .both := by rw [ha,B.row_prime]; decide
  have hd : A.Separate := fun j _ hj => (hn j hj).elim
  have hx : A.ready A.plain (fun _ _ _ => ∅) := by
    intro σ c
    apply A.clear_plain
    exact fun j hj => (hn j hj).elim
  have h₀ : C.MarkBound (fun _ _ _ => ∅) (fun _ _ _ => 0) 21 0 :=
    ⟨by simp, fun _ => Cut.IntegerBill.zero _ _⟩
  obtain ⟨Y,t,hb,hw,_,h₁,h₂⟩ := P.pay A.plain h hd hx h₀
  rw [hp] at h₁
  refine ⟨Y,t,A.unpairedRate,by simpa using hb,A.unpaired_bounds,?_,?_,?_⟩
  · rw [B.left_over h ha,ha] at hw
    simp [B.row_prime h,TicketRole.rate,tallyWeight] at hw
    simp only [tallyWeight,Rat.cast_sum]
    linarith only [hw]
  · exact fun K b σ c i hi => h₁ K b σ c ⟨_,hi⟩
  intro K b σ c i
  have hi : i ∈ A.primes := by simp [TicketSheet.primes,ha,B.row_prime]
  have ht := h₂ K b σ c i hi
  rwa [ha,B.row_contact] at ht

end PrimeBatch

end
end Tuza.ColorPlan


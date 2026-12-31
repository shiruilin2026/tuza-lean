import Tuza.Joint18Schedule

/-! # Charging the actual local counts when the ticket register is executed -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
variable (A : C.TicketSheet J) (U : A.Reserve) (h : IsOptimal (triangles G) F)

def increment (hv : IsFeasible (triangles G) F) (U : A.Reserve) : C.MarkTally :=
  let R := A.register hv U
  fun b _ c => if b then (R.increase c : ℝ) else ((R.edges false c).card : ℝ)

theorem increment_mean (hv : IsFeasible (triangles G) F) :
    C.tallyWeight (A.increment hv U) = ((A.register hv U).netCost : ℝ) := by
  simp [increment,tallyWeight,Register.netCost,Fintype.expect_eq_sum_div_card]

variable {X : C.MarkBuy} {x : C.MarkTally} {d : ℕ} {n : ℝ}
    (hd : A.Separate) (hx : A.ready U X) (hl : C.MarkBound X x d n)
include hd hx hl

theorem finish_mark_bound :
    C.MarkBound (A.finish h U X) (fun b σ c => x b σ c + A.increment h.feasible U b σ c)
      (max d 19) (n + C.release.card) := by
  refine ⟨?_,fun σ => (hl.terms σ).add (A.register h.feasible U).local_increase⟩
  rintro (_|_) σ c
  · refine le_trans ?_ (add_le_add (hl.upper false σ c) le_rfl)
    simp only [finish,increment,Bool.false_eq_true,↓reduceIte]
    exact_mod_cast card_union_le (X false σ c) ((A.register h.feasible U).edges false c)
  exact (A.local_count h U X hd hx (σ := σ) ⟨hl.upper true σ,hl.terms σ⟩).upper c

/-- Unlike a bound on the cardinality of the resulting union alone,
this estimate retains a separate local integer count for §23. -/
theorem finish_with_bill (Y : C.JointBill) :
    ∃ t : C.MarkTally,
      C.MarkBound (fun b σ c => A.finish h U X b σ c ∪ Y.edges b σ c) t (max d 21)
        (n + C.release.card + Y.terms) ∧
      C.tallyWeight t ≤ C.tallyWeight x +
        ((A.register h.feasible U).netCost : ℝ) + (Y.price : ℝ) := by
  refine ⟨_,((A.finish_mark_bound U h hd hx hl).union Y.bound).relax ?_ le_rfl,?_⟩
  · exact max_le (max_le (le_max_left _ _) ((by decide : 19 ≤ 21).trans (le_max_right _ _)))
      (le_max_right _ _)
  rw [C.tally_add,C.tally_add,A.increment_mean]
  exact add_le_add le_rfl Y.paid

omit hd hx hl

variable {ι : Type*} [Fintype ι]

namespace Pairing
variable {A} (P : A.Pairing ι)

structure GroupPaid (P : A.Pairing ι) (hv : IsFeasible (triangles G) F) (U : A.Reserve)
    (Y : C.JointBill) : Prop where
  terms : Y.terms ≤ 3 * Fintype.card ι
  price : Y.price ≤ ∑ j ∈ A.pairedRows, A.requestRate hv U j
  request : ∀ i b σ c, joint (P.r i) (P.u i) (P.w i) c →
    ¬Disjoint (P.request i) (Y.edges b σ c)
  active : ∀ j ∈ A.primes, ∀ b σ c, A.protectedUse hv U j b c (Y.edges b σ c)

theorem grouped : ∃ Y, P.GroupPaid h.feasible U Y := by
  choose B hB using fun i => A.pair_payment U h (P.pair i) (P.first i) (P.second i)
  refine ⟨JointBill.pool B,⟨?_,?_,?_,?_⟩⟩
  · have hh := sum_le_sum (s := univ) (fun i _ => (hB i).terms)
    simpa only [sum_const,card_univ,smul_eq_mul,mul_comm _ 3,JointBill.pool] using hh
  · rw [← P.rate_sum h.feasible U]
    exact sum_le_sum (fun i _ => (hB i).price)
  · exact fun i b σ c hn hd => (hB i).request b σ c hn
      (hd.mono_right (JointBill.includes B i σ))
  intro j hj b σ c
  by_cases hp : (A.row j).paired = true
  · rcases P.full j (mem_filter.mpr ⟨hj,hp⟩) with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact fun ha hd => (hB i).first b σ c ha (hd.mono_right
        (union_subset_union (Subset.refl _) (JointBill.includes B i σ)))
    exact fun ha hd => (hB i).second b σ c ha (hd.mono_right
      (union_subset_union (Subset.refl _) (JointBill.includes B i σ)))
  exact A.collective_base h.feasible U (mem_filter.mp hj).2
    (fun hh => hp (A.individual j h.feasible U hh)) _

end Pairing
end TicketSheet

end
end Tuza.ColorPlan


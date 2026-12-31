import Tuza.Draft18Tariff

/-! # Section 18. One schedule of base purchases and substitutions

Each released base has one row in the sum, indexed by the actual
ordinary book. The accompanying requests may pair users of different
bases. No independence between distinct books is used in summing.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]

namespace Register
variable (R : C.Register) (h : IsOptimal (triangles G) F)

include h in
theorem net18 : R.netCost = ∑ i, ((R.portfolio i).outlay - 72 * mass (R.portfolio i).switch) := by
  have he := congrArg (fun f : (V → Bool) → ℚ => 𝔼 c, f c) (funext (R.increase_eq h))
  simp only [expect_add_distrib,expect_sum_comm] at he
  rw [sum_sub_distrib,← R.outlay_eq h.feasible,← mul_sum]
  unfold netCost outlay mass
  linarith only [he]

end Register

namespace TicketSheet
variable (A : C.TicketSheet J) (U : A.Reserve) (h : IsOptimal (triangles G) F)
    {X : C.MarkBuy} {x : C.MarkTally} {d : ℕ} {n : ℝ}

theorem released18 :
    (A.register h.feasible U).netCost + (∑ j ∈ A.pairedRows, A.requestRate h.feasible U j) +
      (∑ j ∈ A.unpairedRows, A.tariff18 j) ≤
      14 * C.release.card + ∑ j, (A.row j).role.rate := by
  have hb := sum_le_sum (s := univ) (fun i _ => (A.portfolio h.feasible U i).base18 h)
  rw [sum_add_distrib,sum_add_distrib,A.sum18 h.feasible U] at hb
  rw [Register.net18 _ h,← A.rate_sum h.feasible U,add_assoc]
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm _ (14 : ℚ)] at hb
  exact hb

/-- A demand has to be present only when actually removed. In particular,
the additional test of Section 17 is imposed only on reciprocal switches. -/
def ready18 (hv : IsFeasible (triangles G) F) (U : A.Reserve) (X : C.MarkBuy) : Prop :=
  ∀ σ c, (A.register hv U).remove c ⊆ X true σ c

theorem bound18 (hd : (A.register h.feasible U).Unique) (hx : A.ready18 h.feasible U X)
    (hl : C.MarkBound X x d n) :
    C.MarkBound (A.finish h U X) (fun b σ c => x b σ c + A.increment h.feasible U b σ c)
      (max d 19) (n + C.release.card) := by
  refine ⟨?_,fun σ => (hl.terms σ).add (A.register h.feasible U).local_increase⟩
  rintro (_|_) σ c
  · refine le_trans ?_ (add_le_add (hl.upper false σ c) le_rfl)
    simp only [finish,increment,Bool.false_eq_true,↓reduceIte]
    exact_mod_cast card_union_le (X false σ c) ((A.register h.feasible U).edges false c)
  exact ((A.register h.feasible U).substitute_counts h hd
    (A := X true σ) (u := x true σ) (d := d) (B := n)
    ⟨hl.upper true σ,hl.terms σ⟩ (hx σ)).upper c

namespace Assembly
variable {A} {ι : Type*} [Fintype ι] (S : A.Assembly ι)

theorem balance18 {B : C.JointBill} (hb : S.Paid h.feasible U B) :
    (A.register h.feasible U).netCost + B.price + (∑ j ∈ A.unpairedRows, A.tariff18 j)
      ≤ 14 * C.release.card + ∑ j, (A.row j).role.rate + 29/2 * S.outside := by
  linarith only [A.released18 U h,hb.price]

/-- All uses of released bases and all paired requests are settled together.
The unpaired prices are available to Section 19. A D′ end lacking an
exterior base must contribute 14.5 towards its paired request. -/
structure Settled18 (S : A.Assembly ι) (h : IsOptimal (triangles G) F) (U : A.Reserve)
    (X : C.MarkBuy) (x : C.MarkTally) (d : ℕ) (n : ℝ) (Y : C.MarkBuy) (t : C.MarkTally) : Prop where
  localCount : C.MarkBound Y t (max d 21) (n + C.release.card + S.terms)
  cost : C.tallyWeight t + ((∑ j ∈ A.unpairedRows, A.tariff18 j : ℚ) : ℝ) ≤
      C.tallyWeight x + 14 * C.release.card + ((∑ j, (A.row j).role.rate : ℚ) : ℝ)
        + 29/2 * S.outside
  finished : ∀ b σ c, A.finish h U X b σ c ⊆ Y b σ c
  request : ∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (S.claim i).request →
    ¬Disjoint (S.claim i).request (Y b σ c)
  contact : ∀ b σ c j, (A.row j).required b c → ¬Disjoint (A.row j).contact (Y b σ c)
  retained : ∀ b σ c T, A.safe U X b σ c T → ¬Disjoint T (Y b σ c)

theorem actual18 (hd : (A.register h.feasible U).Unique) (hx : A.ready18 h.feasible U X)
    (hl : C.MarkBound X x d n) : ∃ Y t, S.Settled18 h U X x d n Y t := by
  obtain ⟨B,hB⟩ := S.grouped U h
  refine ⟨_,_,⟨((A.bound18 U h hd hx hl).union B.bound).relax ?_ ?_,?_,?_,?_,?_,?_⟩⟩
  · exact max_le (max_le (le_max_left _ _) ((by decide : 19 ≤ 21).trans (le_max_right _ _)))
      (le_max_right _ _)
  · exact add_le_add le_rfl (Nat.cast_le.mpr hB.terms)
  · rw [C.tally_add,C.tally_add,A.increment_mean]
    have hb := (Rat.cast_le (K := ℝ)).mpr (S.balance18 U h hB)
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at hb
    linarith only [hb,B.paid]
  · exact fun _ _ _ => subset_union_left
  · exact fun K b σ c i hn hg => hB.request K b σ c i hn (hg.mono_right subset_union_right)
  · intro b σ c j hr hg
    by_cases ha : A.alone h.feasible U j
    · exact hB.active j (mem_filter.mpr ⟨mem_univ _,ha.1⟩) b σ c hr.1
        (hg.mono_right (union_subset_union (A.keeps h U X b σ c) (Subset.refl _)))
    exact A.requested h j U X σ hr ha (hg.mono_right subset_union_left)
  exact fun _ _ _ _ ht hg => A.retained h U X ht (hg.mono_right subset_union_left)

theorem pay18 (hd : A.Separate) (hx : A.ready U X) (hl : C.MarkBound X x d n) :
    ∃ Y t, S.Settled18 h U X x d n Y t :=
  S.actual18 U h (A.unique h.feasible U hd) (fun σ c => A.removable h U (hx σ c)) hl

end Assembly
end TicketSheet
end
end Tuza.ColorPlan

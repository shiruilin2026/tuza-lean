import Tuza.Draft18Geometry

/-! # Section 22. Summing the Section 15 and 17 short payments

The underlying contacts are indexed by the actual singles. Any larger
sheet can also include light, G, D′ and heads-only nominations. No
condition is imposed on how many of the singles use the same book.
-/
namespace Tuza.ColorPlan.Short18
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Edges V)} (f : E → Sym2 V) (cost : E → ℝ)
    (P : ∀ i : E, C.TicketSite i.val) (Y : E → C.MarkBuy) (y : E → C.MarkTally)
    (H : ∀ i : E, Tuza.ColorPlan.Short18.{v,j} C i.val (f i) (P i) (Y i) (y i) (cost i))

def tally (C : ColorPlan G F) (y : E → C.MarkTally) : C.MarkTally :=
  fun b σ c => ∑ i, y i b σ c

include H

theorem pooled18 :
    C.MarkBound (MarkBuy.pack Y) (tally C y) 12 E.card ∧
      C.tallyWeight (tally C y) + ((∑ i, (P i).fee : ℚ) : ℝ) ≤ ∑ i, cost i := by
  constructor
  · have hl := MarkBound.pack (N := fun _ : E => 1) (fun i => (H i).count)
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hl
    exact hl
  unfold tally
  rw [C.tally_sum y,Rat.cast_sum,← sum_add_distrib]
  exact sum_le_sum (fun i _ => (H i).price)

theorem nonprime : ∀ i j, ((P i).request j).role ≠ .prime := by
  intro i j
  rw [(H i).both]
  decide

variable {J : Type j} [Fintype J] (A : C.TicketSheet J)
    (hs : ∀ i j, ∃ k, A.row k = (P i).request j)
    {X : C.MarkBuy} (hx : ∀ b σ c, MarkBuy.pack Y b σ c ⊆ X b σ c)

include hx in
theorem local18 (i : E) (j : (P i).contacts) : ((P i).request j).local18 X := by
  apply (H i).rule
  exact fun σ c _ ht => hx true σ c (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)

include hs hx in
theorem duties18 (U : A.Reserve) (hd : A.Separate) (K : C.BlockKit) coin σ c
    (i : E) T e k (I : C.Incidence i.val T e k) (hn : ¬K.secured coin σ c T) (he : e ≠ f i) :
    A.Duty18 U X coin σ c T := by
  apply (H i).duty A U hd (hs i) X K coin σ c _ T e k I hn he
  exact fun _ ht => hx coin σ c (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)

end
end Tuza.ColorPlan.Short18

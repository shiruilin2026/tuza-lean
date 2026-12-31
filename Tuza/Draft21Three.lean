import Tuza.LocalMarkCount

/-! ## §21. Counting a bundle of at most three short contacts
The whole sum depends on at most twelve vertex bits. One integer term
therefore suffices, even if several contacts use the same purchased edge. -/
namespace Tuza.ColorPlan
open Finset
open scoped BigOperators

theorem three_bills {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {ι : Type*} [Fintype ι]
    {C : ColorPlan G F} {A : ι → C.MarkBuy} (hn : Fintype.card ι ≤ 3)
    (ha : ∀ i σ, Cut.Reads 4 (A i true σ)) :
    C.MarkBound (MarkBuy.pack A) (fun b σ c => ∑ i, ((A i b σ c).card : ℝ)) 21 2 := by
  refine ⟨fun b σ c => ?_,fun σ => ?_⟩
  · rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have hr : Cut.Reads ((univ : Finset ι).card * 4)
      (fun c => ∑ i, (A i true σ c).card) := by
    apply Cut.Reads.over univ (fun i => A i true σ) (fun i _ => ha i σ)
    intro c d hcd
    exact sum_congr rfl (fun i hi => congrArg Finset.card (hcd i hi))
  have h12 : (univ : Finset ι).card * 4 ≤ 12 := by rw [card_univ]; omega
  simpa only [Nat.cast_sum] using
    (Cut.IntegerBill.natural (hr.mono h12)).relax (by decide : 12 ≤ 21) (by norm_num : (1:ℝ) ≤ 2)

end Tuza.ColorPlan

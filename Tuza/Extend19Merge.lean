import Tuza.Extend19Tariff

/-! # The hard-transfer bound survives merging with every other short list -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)



open Tuza.Requests (routine)
namespace ScarceTable
variable {J : Type*} [Fintype J] (Y : C.ScarceTable) (A : J → C.Short19Request)


variable {I : Type*} [Fintype I] (B : I → C.Short19Request)

theorem merge_labels19 (i : C.scarceSites) : labels19 A i ⊆ labels19 (Sum.elim A B) i := by
  intro r hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  exact mem_image.mpr ⟨.inl j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩

theorem merge_debit19 (j : J) :
    Y.debit19 (Sum.elim A B) (.inl j) ≤ Y.debit19 A j := by
  have hs := card_le_card (merge_labels19 A B (A j).dest)
  simp only [debit19,tariff19,Sum.elim_inl]
  cases Y.rate (A j).dest <;>
    norm_num [ScarceRate.shortPrice,ScarceRate.shortNeighbor,routine]
  split_ifs <;> norm_num
  omega

end ScarceTable

namespace RegularIndex
variable (X : C.RegularIndex) [Nonempty V] (all : Bool)

include h in
theorem hard_merged19 {I : Type*} [Fintype I] (Y : C.ScarceTable) (B : I → C.Short19Request) :
    (∑ i, (C.exteriorPrice19 (X.extLabel19 X.paidGZD19 all i.val).e +
      Y.debit19 (Sum.elim (X.hardOrder19 all) B) (.inl i))) ≤
      171/2 * (X.extHard19 X.paidGZD19 all).card + (Y.costlyExt19 (X.hardOrder19 all)).card +
      5/4 * (univ.filter fun i => Y.rate i = .C4).card :=
  le_trans (sum_le_sum (fun i _ => add_le_add le_rfl (Y.merge_debit19 _ B i)))
    (X.hard_tariff19 h all Y)

end RegularIndex
end
end Tuza.ColorPlan


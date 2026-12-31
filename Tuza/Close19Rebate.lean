import Tuza.Extend19Merge
import Tuza.NetCounts

/-! # The actual priority transfers, including rebates after merging labels

Each entry addressed to a scarce site contributes the difference
between the uniform reserve and the receiver's tariff on the whole
merged family. A K prepayment continues to use the existing K ledger.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace KRequest19
variable {D : Finset (Edges V)} {I : Type*} [Fintype I]
    (Y : C.ScarceTable) (A : J → C.KRequest19 D) (B : I → C.KRequest19 D)

def rebateAt (j : J) : ℝ :=
  if hs : (A j).dest.val ∈ C.scarceSites then
    12 - Y.debit19 (batch A) ⟨j,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  else 0

def rebate : ℝ := ∑ j, rebateAt Y A j

def fullRefund : ℝ := refund A + rebate Y A

theorem rebateAt_nonneg (j : J) : 0 ≤ rebateAt Y A j := by
  unfold rebateAt
  split
  · exact sub_nonneg.mpr (Y.debit_bounds _ _).2
  exact le_rfl

theorem rebate_nonneg : 0 ≤ rebate Y A := sum_nonneg fun j _ => rebateAt_nonneg Y A j

theorem rebate_total :
    rebate Y A + ∑ j, Y.debit19 (batch A) j = 12 * (scarce A).card := by
  have hz : ∑ j ∈ univ \ scarce A, rebateAt Y A j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hn : (A j).dest.val ∉ C.scarceSites :=
      fun hs => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)
    exact dite_eq_right hn
  unfold rebate
  rw [←sum_sdiff (f := rebateAt Y A) (subset_univ (scarce A)),hz,zero_add,
    ←sum_coe_sort (scarce A) (rebateAt Y A),←sum_add_distrib]
  refine (sum_congr rfl (g := fun _ => (12:ℝ)) ?_).trans (by simp [mul_comm])
  intro j _
  rw [rebateAt,dite_eq_left (mem_filter.mp j.property).2,sub_add_cancel]

theorem total_actual (L : C.KLabels D) :
    (∑ S ∈ D, L.budget (pre A) S) + (∑ j, Y.debit19 (batch A) j) ≤
      86 * D.card + (12 * Fintype.card J - fullRefund Y A) := by
  rw [← count A,Nat.cast_add,fullRefund,refund]
  linarith only [rebate_total Y A,Kcost A L]

theorem labels_mono19 (f : J → I) (hf : ∀ j, B (f j) = A j) (i : C.scarceSites) :
    ScarceTable.labels19 (batch A) i ⊆ ScarceTable.labels19 (batch B) i := by
  intro k hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  let u : scarce B := ⟨f j,mem_filter.mpr ⟨mem_univ _,by rw [hf];exact (mem_filter.mp j.property).2⟩⟩
  have he : (batch B u).dest = (batch A j).dest := Subtype.ext (congrArg (fun a => a.dest.val) (hf j))
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he.trans (mem_filter.mp hj).2⟩,
    congrArg KRequest19.red (hf j)⟩

theorem rebateAt_mono (f : J → I) (hf : ∀ j, B (f j) = A j) (j : J) :
    rebateAt Y A j ≤ rebateAt Y B (f j) := by
  by_cases hs : (A j).dest.val ∈ C.scarceSites
  case neg =>
    rw [rebateAt,dite_eq_right hs]
    exact rebateAt_nonneg Y B _
  have hs' : (B (f j)).dest.val ∈ C.scarceSites := by rwa [hf]
  rw [rebateAt,rebateAt,dite_eq_left hs,dite_eq_left hs']
  apply sub_le_sub_left
  let i : C.scarceSites := ⟨(A j).dest.val,hs⟩
  have hi : (⟨(B (f j)).dest.val,hs'⟩ : C.scarceSites) = i :=
    Subtype.ext (congrArg (fun a => a.dest.val) (hf j))
  change (Y.tariff19 (batch B) ⟨_,hs'⟩ : ℝ) ≤ Y.tariff19 (batch A) i
  rw [hi]
  have hx := card_le_card (labels_mono19 A B f hf i)
  unfold ScarceTable.tariff19
  cases Y.rate i <;> norm_num [ScarceRate.shortPrice,ScarceRate.shortNeighbor,Tuza.Requests.routine]
  split_ifs <;> norm_num
  omega

theorem rebate_append : rebate Y A + rebate Y B ≤ rebate Y (Sum.elim A B) := by
  unfold rebate
  rw [Fintype.sum_sum_type]
  exact add_le_add (sum_le_sum fun j _ => rebateAt_mono Y A _ Sum.inl (fun _ => rfl) j)
    (sum_le_sum fun j _ => rebateAt_mono Y B _ Sum.inr (fun _ => rfl) j)

theorem fullRefund_append :
    fullRefund Y A + fullRefund Y B ≤ fullRefund Y (Sum.elim A B) := by
  unfold fullRefund
  rw [add_add_add_comm]
  exact add_le_add (refund_append A B) (rebate_append Y A B)

theorem fullRefund_left : fullRefund Y A ≤ fullRefund Y (Sum.elim A B) :=
  (le_add_of_nonneg_right (add_nonneg (refund_nonneg B) (rebate_nonneg Y B))).trans
    (fullRefund_append Y A B)

end KRequest19

end
end Tuza.ColorPlan


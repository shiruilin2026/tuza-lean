import Tuza.Unified19Pages

/-! # Pooling K requests from disjoint groups of senders

The joint account pays only once for each prepayment. The gain over
the two separate accounts is exactly 14/3 per shared K recipient.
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


def Short19Request.atPair (D : Finset (Edges V)) (a : C.Short19Request) : C.KRequest19 D :=
  ⟨a.source,⟨a.dest.val,mem_union_left _ a.dest.property⟩,a.demand,a.other,a.red,a.joined⟩

namespace KRequest19
variable {I : Type*} [Fintype I] {D : Finset (Edges V)} (A : I → C.KRequest19 D)
    (B : J → C.KRequest19 D)

theorem books_sum : books (Sum.elim A B) = (books A).disjSum (books B) := by
  ext i
  cases i <;> simp [books]

theorem pre_sum : pre (Sum.elim A B) = pre A ∪ pre B := by
  ext S
  simp only [pre,mem_union,mem_image,books_sum]
  constructor
  · rintro ⟨i|j,hi,rfl⟩
    · exact .inl ⟨i,inl_mem_disjSum.mp hi,rfl⟩
    exact .inr ⟨j,inr_mem_disjSum.mp hi,rfl⟩
  rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
  · exact ⟨.inl i,inl_mem_disjSum.mpr hi,rfl⟩
  exact ⟨.inr j,inr_mem_disjSum.mpr hj,rfl⟩

theorem refund_sum :
    refund (Sum.elim A B) = refund A + refund B + 14/3 * (pre A ∩ pre B).card := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (card_union_add_card_inter (pre A) (pre B))
  rw [Nat.cast_add,Nat.cast_add] at h
  unfold refund
  rw [books_sum,card_disjSum,Nat.cast_add,pre_sum]
  linarith only [h]

theorem refund_nonneg : 0 ≤ refund A := le_trans (by positivity) (refund_lower A)

theorem refund_append : refund A + refund B ≤ refund (Sum.elim A B) := by
  rw [refund_sum]
  exact le_add_of_nonneg_right (by positivity)

theorem refund_left : refund A ≤ refund (Sum.elim A B) :=
  (le_add_of_nonneg_right (refund_nonneg B)).trans (refund_append A B)

end KRequest19

end
end Tuza.ColorPlan


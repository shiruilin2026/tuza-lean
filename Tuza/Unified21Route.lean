import Tuza.Short19KRequest

/-! # Mixed receipts for the two old short contacts

Split requests individually by their actual destination. The two ends
of a growing triple may therefore be served by different policies.
A fan recipient costs at most 9, a K recipient at most 14/3, and other
priority recipients at most 12, even in the simultaneous batch. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace MixedReceipts
variable {J : Type*} [Fintype J] (A : J → C.KRequest19 X.mainGroup)

def fans := univ.filter fun j => (A j).dest.val ∈ X.fanMembers
def rest := univ.filter fun j => (A j).dest.val ∉ X.fanMembers
def outside := univ.filter fun j => (A j).dest.val ∉ C.scarceSites

def y (i : fans A) : C.KRequest19 X.fanMembers :=
  let a := A i
  ⟨a.source,⟨a.dest.val,mem_union_right _ (mem_filter.mp i.property).2⟩,
    a.demand,a.other,a.red,a.joined⟩

def book (j : rest A) : C.KRequest19 X.shortMembers :=
  let a := A j
  ⟨a.source,⟨a.dest.val,(mem_union.mp a.dest.property).elim (mem_union_left _)
    (fun ha => (mem_union.mp ha).resolve_left (mem_filter.mp j.property).2)⟩,
    a.demand,a.other,a.red,a.joined⟩

theorem fan_target (i : fans A) : (y A i).dest.val ∈ X.fanMembers := (mem_filter.mp i.property).2

theorem count : (fans A).card + (rest A).card = Fintype.card J := by
  rw [fans,rest,card_filter_add_card_filter_not,card_univ]

theorem routed (i : J) :
    (∃ j, (y A j).contact = (A i).contact) ∨ ∃ j, (book A j).contact = (A i).contact := by
  by_cases h : (A i).dest.val ∈ X.fanMembers
  · exact .inl ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
  exact .inr ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩

theorem outside_count :
    (outside A).card ≤ (fans A).card + (KRequest19.books (book A)).card := by
  let L := (KRequest19.books (book A)).image Subtype.val
  have hh : outside A ⊆ fans A ∪ L := by
    intro j hj
    by_cases hm : (A j).dest.val ∈ X.fanMembers
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hm⟩)
    let i : rest A := ⟨j,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
    exact mem_union_right _ (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem receipt_bound :
    9 * (Fintype.card (fans A) : ℝ) + 12 * Fintype.card (rest A) -
      KRequest19.refund (book A) + 3 * (outside A).card ≤ 12 * Fintype.card J := by
  have hn := (Nat.cast_le (α := ℝ)).mpr (outside_count A)
  rw [Nat.cast_add] at hn
  rw [← count A,Nat.cast_add,Fintype.card_coe,Fintype.card_coe]
  linarith only [hn,KRequest19.refund_lower (book A),
    Nat.cast_nonneg (α := ℝ) (KRequest19.books (book A)).card]

end MixedReceipts
end
end Tuza.ColorPlan.RegularIndex

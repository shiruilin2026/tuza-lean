import Tuza.Unified19D
import Tuza.Unified21Union

/-! # Adding the remaining marked and empty D' sites after any prior registration -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open MixedReceipts

variable (X : C.RegularIndex) (E : Finset (Edges V))

def freshD19 := (X.openClaims E).filter fun i => Nonempty (X.MainD19 (X.entry i))
def freshGroup19 := (X.freshD19 E).image X.entry

theorem fresh_sub19 : X.freshGroup19 E ⊆ X.residual19.image X.entry :=
  image_mono _ ((filter_subset _ _).trans ((X.openClaims_after E).trans (filter_subset _ _)))

theorem fresh_card19 : (X.freshGroup19 E).card = (X.freshD19 E).card :=
  card_image_of_injective _ X.entry.injective

theorem fresh_disjoint19 : Disjoint E (X.freshGroup19 E) := by
  refine disjoint_left.mpr fun S hs hd => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact (mem_filter.mp (X.openClaims_after E (mem_filter.mp hi).1)).2 hs

def freshLabel19 (i : X.freshGroup19 E) : X.MainD19 i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

def freshOrder19 (i : X.freshGroup19 E) := (X.freshLabel19 E i).request

theorem fresh_external19 (i : X.freshGroup19 E) :
    (X.freshOrder19 E i).dest.val ∉ C.scarceSites := by
  let A := X.freshLabel19 E i
  intro hs
  have ha : Nonempty (C.D19Site i.val) :=
    ⟨A.long,A.short,A.last,A.red,A.opposite,A.face,A.basic,A.empty,A.small,A.marked,
      ⟨A.dest.val,hs⟩,A.partner⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp (X.fresh_sub19 E i.property)
  exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,he.symm ▸ ha⟩)

def freshCredit19 : ℝ := 5 * (X.freshD19 E).card +
  3 * (fans (X.freshOrder19 E)).card + KRequest19.refund (book (X.freshOrder19 E))

theorem fresh_saving19 : 8 * (X.freshD19 E).card ≤ X.freshCredit19 E := by
  have hh : univ ⊆ MixedReceipts.outside (X.freshOrder19 E) :=
    fun i hi => mem_filter.mpr ⟨hi,X.fresh_external19 E i⟩
  have hn := Nat.cast_le (α := ℝ) |>.mpr (card_le_card
    hh |>.trans (MixedReceipts.outside_count (X.freshOrder19 E)))
  rw [card_univ,Fintype.card_coe,X.fresh_card19,Nat.cast_add] at hn
  unfold freshCredit19
  linarith only [hn,KRequest19.refund_lower (book (X.freshOrder19 E)),
    Nat.cast_nonneg (α := ℝ) (KRequest19.books (book (X.freshOrder19 E))).card]

include h in
theorem fresh_registered19 :
    X.Registered21 (X.freshGroup19 E) (X.freshCredit19 E)
      (fans (X.freshOrder19 E)) (rest (X.freshOrder19 E)) := by
  let A := X.freshOrder19 E
  let Z (S : Edges V) := if hs : S ∈ X.freshGroup19 E then
    ({(A ⟨S,hs⟩).contact} : Finset (Edges V)) else ∅
  have hp := LatePair.Solo.pool (C := C) (E := X.freshGroup19 E) Z (fun _ => 69) (fun _ => 1)
    (fun S hs => by rw [show Z S = _ from dite_eq_left hs]; exact (X.freshLabel19 E ⟨S,hs⟩).solo h)
  refine ⟨y A,book A,_,_,_,fan_target A,hp,?_,?_,?_⟩
  · intro T ht
    obtain ⟨S,hs,ht⟩ := mem_biUnion.mp ht
    rw [show Z S = _ from dite_eq_left hs,mem_singleton] at ht
    rw [ht]
    exact MixedReceipts.routed A ⟨S,hs⟩
  · simp only [sum_const,nsmul_eq_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) (X.freshGroup19 E).card]
  have hc := congrArg (Nat.cast : ℕ → ℝ) (MixedReceipts.count A)
  rw [Nat.cast_add,Fintype.card_coe,X.fresh_card19] at hc
  rw [freshCredit19,Fintype.card_coe,Fintype.card_coe,sum_const,nsmul_eq_mul,X.fresh_card19]
  dsimp only [A] at hc ⊢
  linarith only [hc]

end RegularIndex

end
end Tuza.ColorPlan


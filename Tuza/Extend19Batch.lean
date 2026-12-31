import Tuza.Extend19Local
import Tuza.Extend19Global

/-! # Routing exterior bases to the three main classes

The conservative selection admits any non-scarce recipient and also
scarce recipients when the long list has at most five entries. The
full selection additionally admits expensive scarce recipients. In
either case we prefer a cheap orientation whenever one exists.
-/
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


structure Exterior19 (X : C.RegularIndex) (S : Edges V) where
  e : Sym2 V
  f : Sym2 V
  p : Sym2 V
  k : Sym2 V
  r : Sym2 V
  W : Edges V
  dest : X.mainGroup
  joined : C.PriorityJoin S dest.val f p k
  prime : C.PrimeRule S {f,p,k} W e f r

namespace Exterior19
variable {X : C.RegularIndex} (A : X.Exterior19 S)

def order : C.KRequest19 X.mainGroup :=
  ⟨S,⟨A.dest.val,mem_union_right _ A.dest.property⟩,A.f,A.p,A.k,A.joined⟩

def Cheap : Prop := A.dest.val ∉ C.scarceSites ∨ (C.fullTriangles A.e).card ≤ 5

def toll : ℝ := if A.Cheap then 0 else 29/16

theorem cost :
    C.exteriorPrice19 A.e + 1/16 +
      (if A.order.dest.val ∉ C.scarceSites then 19/16 else 0) ≤
    74 + (if A.order.dest.val ∉ C.scarceSites then 3 else 0) + A.toll := by
  by_cases hu : A.order.dest.val ∉ C.scarceSites
  · have hh : A.Cheap := .inl hu
    rw [ite_eq_left hu,ite_eq_left hu,toll,ite_eq_left hh]
    linarith only [C.exterior_cap19 A.e]
  rw [ite_eq_right hu,ite_eq_right hu,toll]
  split
  · rename_i hx
    linarith only [exterior_five19 (hx.resolve_left hu)]
  linarith only [C.exterior_cap19 A.e]

end Exterior19

variable (X : C.RegularIndex) (E : Finset (Edges V)) (all : Bool)

def admitsExterior19 (S : Edges V) := ∃ A : X.Exterior19 S, A.Cheap ∨ all = true
def extSites19 := (X.openClaims E).filter fun i => X.admitsExterior19 all (X.entry i)
def extGroup19 := (X.extSites19 E all).image X.entry

theorem ext_sub19 : X.extGroup19 E all ⊆ X.residual19.image X.entry :=
  image_mono _ ((filter_subset _ _).trans ((X.openClaims_after E).trans (filter_subset _ _)))

theorem ext_card19 : (X.extGroup19 E all).card = (X.extSites19 E all).card :=
  card_image_of_injective _ X.entry.injective

theorem ext_disjoint19 : Disjoint E (X.extGroup19 E all) := by
  refine disjoint_left.mpr fun S hs hd => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact (mem_filter.mp (X.openClaims_after E (mem_filter.mp hi).1)).2 hs

theorem ext_admit19 (i : X.extGroup19 E all) : X.admitsExterior19 all i.val := by
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

def extLabel19 (i : X.extGroup19 E all) : X.Exterior19 i.val :=
  if hx : ∃ A : X.Exterior19 i.val, A.Cheap then hx.choose
  else (X.ext_admit19 E all i).choose

def extOrder19 (i : X.extGroup19 E all) := (X.extLabel19 E all i).order

def extHard19 := univ.filter fun i => ¬(X.extLabel19 E all i).Cheap

theorem ext_hard19 (i : X.extGroup19 E all) :
    i ∈ X.extHard19 E all ↔ ¬ ∃ A : X.Exterior19 i.val, A.Cheap := by
  rw [extHard19,mem_filter,extLabel19]
  refine ⟨fun hh hx => hh.2 ?_,fun hn => ⟨mem_univ _,fun h => hn ⟨_,h⟩⟩⟩
  rw [dite_eq_left hx]
  exact hx.choose_spec

theorem ext_none19 : X.extHard19 E false = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨A,ha⟩ := X.ext_admit19 E false i
  exact (X.ext_hard19 E false i).mp hi ⟨A,ha.resolve_right (by decide)⟩

def extOutside19 := MixedReceipts.outside (X.extOrder19 E all)

def extCredit19 : ℝ := 74 * (X.extGroup19 E all).card +
  3 * (fans (X.extOrder19 E all)).card + KRequest19.refund (book (X.extOrder19 E all)) -
    ∑ i, C.exteriorPrice19 (X.extLabel19 E all i).e

theorem ext_saving19 :
    (X.extSites19 E all).card + 19 * ((X.extOutside19 E all).card : ℝ) ≤
      16 * X.extCredit19 E all + 29 * (X.extHard19 E all).card := by
  let A := X.extOrder19 E all
  have hc := congrArg (Nat.cast : ℕ → ℝ) (MixedReceipts.count A)
  rw [Nat.cast_add,Fintype.card_coe] at hc
  have hr := MixedReceipts.receipt_bound A
  simp only [Fintype.card_coe] at hr
  have hh := sum_le_sum (s := univ) (fun i _ => (X.extLabel19 E all i).cost)
  simp only [sum_add_distrib,show ∀ i, (X.extLabel19 E all i).toll =
      (if ¬ (X.extLabel19 E all i).Cheap then 29/16 else 0) from fun i => by rw [ite_not]; rfl,
    ← sum_filter,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_coe] at hh
  rw [← X.ext_card19 E all]
  change (∑ i, C.exteriorPrice19 (X.extLabel19 E all i).e) +
      (X.extGroup19 E all).card * (1/16) + (MixedReceipts.outside A).card * (19/16) ≤
      ((X.extGroup19 E all).card : ℝ) * 74 + (MixedReceipts.outside A).card * 3 +
      (X.extHard19 E all).card * (29/16) at hh
  unfold extCredit19 extOutside19
  dsimp only [A] at hr hc hh ⊢
  linarith only [hc,hr,hh]

include h in
theorem ext_registered19 :
    X.OpenRegister19 (X.extGroup19 E all) (X.extCredit19 E all)
      (fans (X.extOrder19 E all)) (rest (X.extOrder19 E all)) := by
  let A := X.extOrder19 E all
  let Z (S : Edges V) := if hs : S ∈ X.extGroup19 E all then
    ({(A ⟨S,hs⟩).contact} : Finset (Edges V)) else ∅
  let q (S : Edges V) := if hs : S ∈ X.extGroup19 E all then
    C.exteriorPrice19 (X.extLabel19 E all ⟨S,hs⟩).e else 0
  have hp := LatePair.OpenSolo19.pool (C := C) (E := X.extGroup19 E all) Z q (fun _ => 1)
    (fun S hs => by
      rw [show Z S = _ from dite_eq_left hs,show q S = _ from dite_eq_left hs]
      exact (X.extLabel19 E all ⟨S,hs⟩).prime.solo19 h)
  refine ⟨y A,book A,_,_,_,fan_target A,hp,?_,?_,?_⟩
  · intro T ht
    obtain ⟨S,hs,ht⟩ := mem_biUnion.mp ht
    rw [show Z S = _ from dite_eq_left hs,mem_singleton] at ht
    rw [ht]
    exact MixedReceipts.routed A ⟨S,hs⟩
  · simp only [sum_const,nsmul_eq_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) (X.extGroup19 E all).card]
  have hc := congrArg (Nat.cast : ℕ → ℝ) (MixedReceipts.count A)
  rw [Nat.cast_add,Fintype.card_coe] at hc
  have hq : (∑ S ∈ X.extGroup19 E all, q S) =
      ∑ i, C.exteriorPrice19 (X.extLabel19 E all i).e := by
    rw [← sum_coe_sort _ q]
    exact sum_congr rfl fun i _ => by simp [q,i.property]
  rw [extCredit19,Fintype.card_coe,Fintype.card_coe,hq]
  dsimp only [A] at hc ⊢
  linarith only [hc]

end RegularIndex
end
end Tuza.ColorPlan


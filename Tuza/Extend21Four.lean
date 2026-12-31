import Tuza.Extend21Joint

/-! # Settling a growing triple with no extra base on the long edge

The remaining four-contact case requires just the right-hand singleton.
Charge 145/2 locally and route the singleton to any main recipient.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


structure Four21 (X : C.RegularIndex) (S : Edges V) where
  a : V
  x : V
  y : V
  u : V
  v : V
  shape : S = tri a x y
  data : C.Growing21 a x y u v
  short : C.baseTriangles s(x,y) = ∅
  dest : X.mainGroup
  joined : C.PriorityJoin S dest.val s(a,y) s(y,u) s(a,u)

def Four21.request (A : X.Four21 S) : C.KRequest19 X.mainGroup :=
  ⟨S,⟨A.dest.val,mem_union_right _ A.dest.property⟩,_,_,_,A.joined⟩

include h in
theorem Four21.solo (A : X.Four21 S) :
    LatePair.Solo C S {A.request.contact} (145/2) 2 :=
  Eq.mpr (congrArg (fun T => LatePair.Solo C T {A.request.contact} (145/2) 2) A.shape)
    (A.data.no_second h A.short)

open MixedReceipts

variable (X : C.RegularIndex) (E : Finset (Edges V))

def fourSites21 := (X.openClaims E).filter fun i => Nonempty (X.Four21 (X.entry i))
def fourGroup21 := (X.fourSites21 E).image X.entry

theorem four_sub21 : X.fourGroup21 E ⊆ X.residual19.image X.entry :=
  image_mono _ ((filter_subset _ _).trans ((X.openClaims_after E).trans (filter_subset _ _)))

theorem four_card21 : (X.fourGroup21 E).card = (X.fourSites21 E).card :=
  card_image_of_injective _ X.entry.injective

theorem four_disjoint21 : Disjoint E (X.fourGroup21 E) := by
  refine disjoint_left.mpr fun S hs hd => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact (mem_filter.mp (X.openClaims_after E (mem_filter.mp hi).1)).2 hs

def fourLabel21 (i : X.fourGroup21 E) : X.Four21 i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

def fourOrder21 (i : X.fourGroup21 E) := (X.fourLabel21 E i).request


def fourCredit21 : ℝ := 3/2 * (X.fourSites21 E).card +
  3 * (fans (X.fourOrder21 E)).card + KRequest19.refund (book (X.fourOrder21 E))

theorem four_saving21 : 3/2 * (X.fourSites21 E).card ≤ X.fourCredit21 E := by
  unfold fourCredit21
  linarith only [KRequest19.refund_lower (book (X.fourOrder21 E)),
    Nat.cast_nonneg (α := ℝ) (KRequest19.books (book (X.fourOrder21 E))).card,
    Nat.cast_nonneg (α := ℝ) (fans (X.fourOrder21 E)).card]

include h in
theorem four_registered21 :
    X.Registered21 (X.fourGroup21 E) (X.fourCredit21 E)
      (fans (X.fourOrder21 E)) (rest (X.fourOrder21 E)) := by
  let A := X.fourOrder21 E
  let Z (S : Edges V) := if hs : S ∈ X.fourGroup21 E then
    ({(A ⟨S,hs⟩).contact} : Finset (Edges V)) else ∅
  have hp := LatePair.Solo.pool (C := C) (E := X.fourGroup21 E) Z (fun _ => 145/2) (fun _ => 2)
    (fun S hs => by rw [show Z S = _ from dite_eq_left hs]; exact (X.fourLabel21 E ⟨S,hs⟩).solo h)
  refine ⟨y A,book A,_,_,_,fan_target A,hp,?_,?_,?_⟩
  · intro T ht
    obtain ⟨S,hs,ht⟩ := mem_biUnion.mp ht
    rw [show Z S = _ from dite_eq_left hs,mem_singleton] at ht
    rw [ht]
    exact MixedReceipts.routed A ⟨S,hs⟩
  · simp only [sum_const,nsmul_eq_mul]
    exact le_of_eq (mul_comm _ _)
  have hc := congrArg (Nat.cast : ℕ → ℝ) (MixedReceipts.count A)
  rw [Nat.cast_add,Fintype.card_coe,X.four_card21] at hc
  rw [fourCredit21,Fintype.card_coe,Fintype.card_coe,sum_const,nsmul_eq_mul,X.four_card21]
  dsimp only [A] at hc ⊢
  linarith only [hc]


def withFour21 := E ∪ X.fourGroup21 E

theorem four_open21 (hu : i ∈ X.openClaims (X.withFour21 E)) :
    i ∈ X.openClaims E ∧ ¬ Nonempty (X.Four21 (X.entry i)) := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have ho : i ∈ X.openClaims E := by
    refine mem_sdiff.mpr ⟨hu,fun h₁ => hn ?_⟩
    rcases mem_union.mp h₁ with ha|ha
    · exact mem_union_left _ ha
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,
      mem_union_left _ (mem_filter.mp ha).2⟩)
  have hs := (mem_filter.mp (X.openClaims_after E ho)).1
  refine ⟨ho,fun hd => hn (mem_union_right _ (mem_filter.mpr ⟨hs,mem_union_right _ ?_⟩))⟩
  exact mem_image_of_mem X.entry (mem_filter.mpr ⟨ho,hd⟩)

include h hi in
theorem four_outside21 (hu : i ∈ X.openClaims (X.withFour21 E))
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t) :
    C.baseTriangles e = ∅ ∧ ∃ U p, U ∉ X.mainGroup ∧ C.PriorityJoin (X.entry i) U g p r := by
  have hn := X.no_fifth21 h hi (mem_sdiff.mp hu).1 A J
  have hh := (X.four_open21 E hu).2
  refine ⟨hn,?_⟩
  generalize X.entry i = S at A hh ⊢
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := A.coordinates h.feasible
  obtain ⟨u,rfl,_⟩ := A.paired_red h.feasible
  obtain ⟨v,rfl,H⟩ := A.long_join h.feasible J
  let W : C.Growing21 a x y u v := ⟨A,J,H⟩
  obtain ⟨U,hU⟩ := W.second_request h
  exact ⟨U,_,fun ht => hh ⟨a,x,y,u,v,rfl,W,hn,⟨U,ht⟩,hU⟩,hU⟩

end
end Tuza.ColorPlan.RegularIndex

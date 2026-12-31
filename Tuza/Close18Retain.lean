import Tuza.Close18Budget

/-! # The actual count for a register after deletion of canceled books -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def bookBuy (t : C.release) : C.MarkBuy := fun b _ c =>
  if t ∈ H.withdrawn then ∅ else (A.portfolio h.feasible A.plain t).edges b c

def retained := MarkBuy.pack H.bookBuy
def retainedBill : C.MarkTally := fun b σ c => ∑ t, ((H.bookBuy t b σ c).card : ℝ)

theorem retained_bound : C.MarkBound H.retained H.retainedBill 19 C.release.card := by
  have hh (t : C.release) : C.MarkBound (H.bookBuy t)
      (fun b σ c => (H.bookBuy t b σ c).card) 19 1 := by
    apply MarkBound.exact_size
    intro σ
    by_cases ht : t ∈ H.withdrawn
    · simp only [bookBuy,ht,ite_true,card_empty]
      exact ⟨∅,by simp,fun _ _ _ => rfl⟩
    simp only [bookBuy,ht,ite_false]
    exact (A.portfolio h.feasible A.plain t).reads.map Finset.card
  unfold retained retainedBill
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using
    MarkBound.pack (N := fun _ => 1) hh

theorem retained_weight :
    C.tallyWeight H.retainedBill = ((∑ t, H.retainedPrice t : ℚ) : ℝ) := by
  unfold retainedBill
  rw [C.tally_sum (fun t b σ c => (H.bookBuy t b σ c).card),Rat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [C.tally_exact]
  by_cases ht : t ∈ H.withdrawn <;>
    simp [markBill,bookBuy,ht,retainedPrice,TicketPortfolio.outlay]

theorem keep_edge (j : B.Line J ι) {e : Sym2 V} {σ : C.B → Fin 3}
    (hw : (A.row j).book ∉ H.withdrawn)
    (ht : e ∈ (A.row j).contact) (he : e ∈ (A.register h.feasible A.plain).edges b c) :
    e ∈ H.retained b σ c := by
  obtain ⟨t,_,ht'⟩ := mem_biUnion.mp he
  have hh : e = (A.register h.feasible A.plain).edge t := by
    unfold TicketPortfolio.edges at ht'
    split at ht'
    · exact mem_singleton.mp ht'
    simp at ht'
  have he' : e ∈ fixedEdges t.val := hh.symm ▸ (A.register h.feasible A.plain).base t
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary t.property)
  have hf := (mem_sdiff.mp ho).1
  have hmem := fixed_subset _ he'
  have hbook : t = (A.row j).book := by
    rw [Nomination.contact,book_sides,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Subtype.ext (h.feasible.owner hf
        (mem_sdiff.mp (mem_filter.mp (C.ordinary (A.row j).book.property)).1).1
        hmem (fixed_subset _ (A.row j).fixed))
    · obtain ⟨T,hT,heT⟩ := (A.row j).single
      have hg := h.feasible.owner hf hT hmem (by simpa [Nomination.demand] using heT)
      rw [hg] at hc
      simp at hc
    exact ((A.row j).use.red.out (mem_union_left _ (mem_biUnion.mpr ⟨_,hf,hmem⟩))).elim
  refine mem_biUnion.mpr ⟨t,mem_univ _,?_⟩
  rw [bookBuy,ite_eq_right (hbook.symm ▸ hw)]
  exact ht'

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan


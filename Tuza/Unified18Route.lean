import Tuza.Unified18Address

/-! # Charge an ordinary short receipt at each unmatched D′ sender -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut WeakBatch
namespace RegularIndex
variable (X : C.RegularIndex) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (K : C.BlockKit) {O : Finset (Edges V)} (L : C.KLabels O)
    (M : ShortGrouping O L.red L.spoke) (Y : C.ScarceTable)
    (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i))
    {ι : Type*} [Fintype ι] (Z : ι → C.Short19Request) (E : C.PrimeBatch J)

variable (he : ∀ i, E.single i ∉ C.scarceSites)
    (d : E.singlesLeft → C.scarceSites)
    (hm : ∀ i : E.singlesLeft, ¬Disjoint (E.request i) (d i).val)

def mixedInbox : ι ⊕ E.singlesLeft → C.Short19Request :=
  Sum.elim Z (E.sendTo h he d hm)

include h he hm
omit [Fintype ι] in
theorem mixed_listed (i : J) (hi : i ∈ E.singlesLeft) :
    ∃ j, (mixedInbox h Z E he d hm j).contact = E.request i :=
  ⟨.inr ⟨i,hi⟩,E.sent h he d hm _⟩

/-- Multiple labels have their actual combined meaning: two requests
with the same red still count only once at the receiver. -/
theorem mixed_debit (τ : J → ℚ) (ht : ∀ i, τ i = 43/4 ∨ τ i = 12)
    (hf : ∀ i, Y.rate (d i) = .C4 →
      2 ≤ (ScarceTable.labels19 (mixedInbox h Z E he d hm) (d i)).card) :
    (∑ j, Y.debit19 (mixedInbox h Z E he d hm) j) ≤
      (∑ j : ι, Y.debit19 (mixedInbox h Z E he d hm) (.inl j)) +
      ((∑ i ∈ E.singlesLeft, τ i : ℚ) : ℝ) := by
  rw [Fintype.sum_sum_type,← sum_coe_sort E.singlesLeft τ,Rat.cast_sum]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  have hh : (mixedInbox h Z E he d hm (.inr i)).dest = d i := E.target h he d hm i
  refine (Y.reduced_debit _ _ ?_).trans ?_
  · rw [hh]
    exact hf i
  rcases ht i with hh'|hh' <;> rw [hh'] <;> norm_num

end RegularIndex

end
end Tuza.ColorPlan


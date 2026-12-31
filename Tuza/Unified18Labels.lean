import Tuza.Unified18Paired

/-! # Distinct senders at one recipient force distinct labels -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (E : C.PrimeBatch J)

omit [Fintype J] in
theorem outside_scarce (i : J) (hl : (C.basicTriangles (E.long i)).Nonempty) :
    E.single i ∉ C.scarceSites := by
  intro hs
  have ha := (mem_filter.mp hs).2.2 _ (E.rule i).short _ (E.rule i).long (E.different i)
  exact ha.elim (fun he => notMem_empty _ (he ▸ (E.rule i).primary)) hl.ne_empty

end PrimeBatch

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

include h he hm Y

theorem distinct_receipts (i : E.singlesLeft) (j : ι ⊕ E.singlesLeft)
    (hd : (mixedInbox h Z E he d hm j).dest = d i)
    (hs : (mixedInbox h Z E he d hm j).source ≠ E.single i) :
    2 ≤ (ScarceTable.labels19 (mixedInbox h Z E he d hm) (d i)).card := by
  let Q := mixedInbox h Z E he d hm
  have hi : (Q (.inr i)).dest = d i := E.target h he d hm i
  have hq : (Q (.inr i)).source = E.single i := (E.destination h he d hm i).choose_spec.1
  have hm' (k : ι ⊕ E.singlesLeft) (hk : (Q k).dest = d i) :
      (Q k).red ∈ ScarceTable.labels19 Q (d i) :=
    mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  change 2 ≤ (ScarceTable.labels19 Q (d i)).card
  by_contra hh
  have hc : (ScarceTable.labels19 Q (d i)).card ≤ 1 := by omega
  have hr := card_le_one.mp hc _ (hm' j hd) _ (hm' (.inr i) hi)
  exact hs (((Q j).same_contact h.feasible Y _ (hd.trans hi.symm) hr).2.trans hq)

theorem two_senders (i : E.singlesLeft)
    (hs : (∃ k, k ≠ i ∧ d k = d i) ∨
      (∃ j, (Z j).dest = d i ∧ (Z j).source ≠ E.single i)) :
    2 ≤ (ScarceTable.labels19 (mixedInbox h Z E he d hm) (d i)).card := by
  rcases hs with ⟨k,hn,hk⟩|⟨j,hj,hn⟩
  · apply distinct_receipts h Y Z E he d hm i (.inr k) ((E.target h he d hm k).trans hk)
    exact fun hh => hn (Subtype.ext (E.unique
      ((E.destination h he d hm k).choose_spec.1.symm.trans hh)))
  exact distinct_receipts h Y Z E he d hm i (.inl j) hj hn

end RegularIndex

end
end Tuza.ColorPlan


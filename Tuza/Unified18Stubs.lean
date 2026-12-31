import Tuza.Unified18Settlement
import Tuza.BulkRegister

/-! # Disjoint owning singles suffice to place the nominations on one sheet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace RegularIndex
variable (X : C.RegularIndex) (h : IsOptimal (triangles G) F)
    {K : C.BlockKit} (B : WeakBatch K)
    (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i))
    (E : C.PrimeBatch J)

def OrdinaryStubs :=
  ∀ i ∈ U, ∀ j, ((R i).request j).role ≠ .both ∧ ((R i).request j).role ≠ .prime

include h
theorem unified_stubs (H : X.OrdinaryStubs U R)
    (ho : ∀ i ∈ U, X.entry i ∉ B.sites)
    (he : ∀ j, E.single j ∉ B.sites)
    (ha : ∀ j, ∀ i ∈ U, E.single j ≠ X.entry i) :
    ∃ A : C.TicketSheet (B.Line J (X.Stubs U R)), B.Schema h E (X.stub U R) A := by
  refine B.assemble h E (X.stub U R) he (X.stub_injective h U R) ?_ ?_
    (fun k => (H _ k.1.property k.2).2) (fun k => (H _ k.1.property k.2).1)
  · exact fun j => B.elsewhere h.feasible (X.stub U R) j (R j.1).single
      ((R j.1).demand j.2) (ho _ j.1.property)
  intro j k hk
  have ht := (E.row_contact h j).trans hk
  have hm : (X.stub U R k).demand ∈ (E.row h j).contact := by
    rw [ht]
    exact (X.stub U R k).mem_demand
  exact ha j k.1 k.1.property ((E.row h j).owner h.feasible (E.rule j).single
    (E.demand h j (E.row_contact h j)) (R k.1).single ((R k.1).demand k.2) hm)

end RegularIndex

end
end Tuza.ColorPlan


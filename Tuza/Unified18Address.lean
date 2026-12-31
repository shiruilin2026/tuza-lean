import Tuza.Unified18Paid

/-! # Form the §19 receipts from actual unmatched D′ contacts at scarce destinations -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (E : C.PrimeBatch J) (h : IsOptimal (triangles G) F)
    (he : ∀ i, E.single i ∉ C.scarceSites)
    (d : E.singlesLeft → C.scarceSites)
    (hm : ∀ i : E.singlesLeft, ¬Disjoint (E.request i) (d i).val)

include h he hm
theorem destination (i : E.singlesLeft) :
    ∃ Z : C.Short19Request, Z.source = E.single i ∧ Z.dest = d i ∧
      Z.contact = E.request i := by
  have hs := (mem_filter.mp (d i).property).2.1.1
  have A := E.rule i
  obtain ⟨ht,p,_,r,hr,hT⟩ := C.mem_basicTriangles.mp A.primary
  obtain ⟨e,hf,hd⟩ := not_disjoint_iff.mp (hm i)
  rw [hT,mem_insert,mem_insert,mem_singleton] at hf
  have hn : e ≠ E.short i := by
    rintro rfl
    have hh := singleton_injective (h.feasible.owner A.single hs
      (show E.short i ∈ support {E.single i} by simpa using A.short)
      (by simpa using hd))
    exact he i (hh.symm ▸ (d i).property)
  have hh : e = p := (hf.resolve_left hn).resolve_right (fun he =>
    hr (mem_union_left _ (IsFeasible.single_sub hs (he ▸ hd))))
  have hp : p ∈ (d i).val := hh ▸ hd
  exact ⟨⟨_,d i,_,_,_,A.single,hs,A.short,hp,hr,hT ▸ ht⟩,rfl,rfl,hT.symm⟩

def sendTo (i : E.singlesLeft) : C.Short19Request :=
  (E.destination h he d hm i).choose

theorem sent (i : E.singlesLeft) : (E.sendTo h he d hm i).contact = E.request i :=
  (E.destination h he d hm i).choose_spec.2.2

theorem target (i : E.singlesLeft) : (E.sendTo h he d hm i).dest = d i :=
  (E.destination h he d hm i).choose_spec.2.1

end PrimeBatch

namespace ScarceTable
variable (Y : C.ScarceTable) (Z : J → C.Short19Request)

/-- Only the lone-label large C case can exceed the reduced D′ tariff. -/
theorem reduced_debit (i : J)
    (hc : Y.rate (Z i).dest = .C4 → 2 ≤ (labels19 Z (Z i).dest).card) :
    Y.debit19 Z i ≤ 43/4 := by
  unfold debit19 tariff19
  cases hr : Y.rate (Z i).dest <;>
    norm_num [ScarceRate.shortPrice,ScarceRate.shortNeighbor,Tuza.Requests.routine]
  simp [hc hr]

end ScarceTable

end
end Tuza.ColorPlan


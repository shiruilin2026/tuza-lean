import Tuza.Joint18Rates

/-! # Pointwise cancellation for an individual D′ nomination -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
variable (A : C.TicketSheet J) (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J)

def waive (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) (b : Bool) (c : V → Bool) :=
  let P := A.portfolio hv U (A.row j).book
  let a := (A.row j).a
  (A.data (A.row j).book).cancel (P.singles b) (P.unconditional ∅ b) a (P.Y a) (P.T a) c

def retainedUse (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) (b : Bool) (c : V → Bool) :=
  (A.row j).active c ∧ ¬ A.waive hv U j b c

def rebate (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) :=
  72 * mass (A.waive hv U j true) + 44 * mass (A.waive hv U j false)

include hv

theorem individual_charge (ha : A.alone hv U j) :
    A.requestRate hv U j = 261/8 - A.rebate hv U j := by
  rw [requestRate,TicketPortfolio.requestRate,ite_eq_left ha.2]
  rfl

theorem collective_charge (hp : (A.row j).paired = true) (hr : (A.row j).role = .prime)
    (ha : ¬ A.alone hv U j) : A.requestRate hv U j = 29/2 := by
  have he : (A.row j).a ∈ (A.portfolio hv U (A.row j).book).paired :=
    (A.paired _).mpr ⟨_,rfl,hp,rfl⟩
  rw [requestRate,TicketPortfolio.requestRate,ite_eq_right (fun hh => ha ⟨hr,hh⟩),ite_eq_left he]

theorem waived (ha : A.alone hv U j) (hc : A.waive hv U j b c) :
    (A.row j).active c ∧ spin (A.row j).b (A.row j).y (A.row j).flag c ∧
      (A.row j).base ∈ (A.register hv U).edges b c := by
  let i := (A.row j).book
  let P := A.portfolio hv U i
  have he := (activation (A.data i) _ c).mp ⟨hc.1.1,hc.2.1⟩
  have he' : (A.row j).active c := by
    rw [A.demand j hv,show s((A.data i).b,(A.data i).x) = _ from (A.label j hv).symm] at he
    exact he
  refine ⟨he',(A.spin_eq j hv he' _).mp ?_,?_⟩
  · have hh := hc.2.2
    simp only [portfolio,A.at_row j hv] at hh
    exact hh
  rw [← A.edge j hv U]
  refine mem_biUnion.mpr ⟨i,mem_univ _,P.mem_edges.mpr ?_⟩
  obtain ⟨hl,hz,hi,hk⟩ := ha.2
  rw [TicketPortfolio.event,ite_eq_right hl,dite_eq_right hz,ite_eq_right hi,ite_eq_left hk]
  exact hc.1

/-- The cancellation and the actual activation together use at most 18
bits, because the individual itself occupies one of the eight slots. -/
theorem retained_reads (ha : A.alone hv U j) :
    Cut.Reads 18 (A.retainedUse hv U j true) := by
  let i := (A.row j).book
  let P := A.portfolio hv U i
  let D := A.data i
  let a := (A.row j).a
  have hp : P.pairedMode := ha.2
  obtain ⟨hl,hz,hi,hk⟩ := hp
  have hh : a ∈ P.I := (A.belongs _).mpr ⟨j,rfl,ha.1,rfl⟩
  have hI := card_pos.mpr (nonempty_iff_ne_empty.mpr hi)
  have hu : P.users.card ≤ 8 := by rw [P.users_card]; omega
  have hL : P.L.card + P.M.card ≤ 7 := by unfold TicketPortfolio.count at hl; omega
  have hb : P.readsBits.card ≤ 17 := by
    rw [TicketPortfolio.readsBits,TicketPortfolio.specialBits,dite_eq_right hz,union_empty]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_le_two hu))
      (card_image_le.trans ((card_union_le _ _).trans hL)))
  refine ⟨insert (P.Y a) P.readsBits,(card_insert_le _ _).trans (by omega),?_⟩
  intro c d he
  have h0 := fun v hv => he v (mem_insert_of_mem hv)
  have hb' : c D.b = d D.b := h0 _ (by simp [TicketPortfolio.readsBits,D,i])
  have hx : c D.x = d D.x := h0 _ (by simp [TicketPortfolio.readsBits,D,i])
  have ha' : c a = d a := h0 _ (mem_union_left _ (mem_union_right _ (mem_union_right _
    (mem_union_right _ hh))))
  have hy := he _ (mem_insert_self _ _)
  have hx' : D.active a c ↔ D.active a d := by simp [Tests.active,spin,ha',hb']
  have heq (x) : (A.row j).active x ↔ D.cross x ∧ D.active a x := by
    rw [activation]
    change _ ↔ Simultaneous x (demandAt (A.data (A.row j).book) (A.row j).a) _
    rw [A.demand j hv,show s(D.b,D.x) = _ from (A.label j hv).symm]
    rfl
  have hevent := P.event_bits c d h0
  rw [TicketPortfolio.event,ite_eq_right hl,dite_eq_right hz,ite_eq_right hi,ite_eq_left hk,
      TicketPortfolio.event,ite_eq_right hl,dite_eq_right hz,ite_eq_right hi,ite_eq_left hk] at hevent
  change ((A.row j).active c ∧ ¬ D.cancel (P.singles true) (P.unconditional ∅ true) a (P.Y a) (P.T a) c) =
    ((A.row j).active d ∧ ¬ D.cancel (P.singles true) (P.unconditional ∅ true) a (P.Y a) (P.T a) d)
  rw [heq,heq,Tests.cancel,Tests.cancel]
  exact propext (and_congr (and_congr (by simp [Tests.cross,spin,hx,hb']) hx')
    (not_congr (and_congr hevent (and_congr hx' (by simp [spin,hy,hb'])))))

end TicketSheet

end
end Tuza.ColorPlan


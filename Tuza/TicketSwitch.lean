import Tuza.TicketNames

/-! # Substituting the one reciprocal spoke on heads

A switch deletes the two short purchases only when both contacts on
each short demand activate and the additional test, if any, passes.
The replacement covers the base and the unique basic spoke contact
on each affected demand.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {D : Tickets.Tests V} {a y : V} {c : V → Bool}

theorem ProbeOn.sole (U : C.ProbeOn D a) {T S : Finset (Sym2 V)}
    (ht : C.BasicSpoke (demandAt D a) T) (hs : C.BasicSpoke (demandAt D a) S) : T = S := by
  unfold ProbeOn at U
  unfold demandAt at ht hs
  split_ifs at U ht hs <;> exact (U.sole _ ht).trans (U.sole _ hs).symm

theorem UseOn.demand_inj (U : C.UseOn D a) (H : C.UseOn D y)
    (h : IsFeasible (triangles G) F) (he : demandAt D a = demandAt D y) : a = y := by
  have hu := U.away h
  have hv := H.away h
  unfold demandAt at he
  split_ifs at he <;> rw [Sym2.eq_iff] at he <;> grind only

namespace TicketPortfolio
variable (P : C.TicketPortfolio D) (h : IsOptimal (triangles G) F)

def switch (c : V → Bool) := P.rebate ∧ D.bonus (P.L ∪ P.B) P.reserve P.T c

def remove (c : V → Bool) :=
  if P.switch c then P.L.image (demandAt D) else ∅

def insertSpoke (c : V → Bool) :=
  if P.switch c then P.L.image (fun a => s(a,D.tip a)) else ∅

def individualDebit : ℚ :=
  if P.pairedMode then ∑ a ∈ P.I, (261/8 - D.saved P.L P.M P.B a (P.Y a) (P.T a))
  else 0

theorem net : P.localDebit = P.individualDebit - 72 * mass P.switch := by
  by_cases hr : P.rebate
  · have hp : ¬P.pairedMode := fun h => h.2.2.1 hr.2.2.1
    simp [localDebit,individualDebit,switch,hp,hr,mass]
  simp [localDebit,individualDebit,switch,hr,mass,bit]

include h

theorem pair (hs : P.switch c) :
    ∃ a y, a ≠ y ∧ D.tip a = y ∧ D.tip y = a ∧ P.L = {a,y} := by
  obtain ⟨⟨_,_,_,⟨hl,_,_⟩,a,ha,hy⟩,_⟩ := hs
  have hu := P.group.valid h
  have h₁ := mem_union_left P.M ha
  have hn := (hu.fresh _ h₁).symm
  have ht := (hu.pair a h₁ (mem_union_left _ hy)).1
  exact ⟨_,_,hn,rfl,ht,(eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hy⟩) (by rw [hl,card_pair hn])).symm⟩

theorem removed (c : V → Bool) :
    ((P.remove c).card : ℚ) = 2 * bit (P.switch c) := by
  by_cases hs : P.switch c
  · have hi : Set.InjOn (demandAt D) P.L := by
      intro a ha y hy he
      exact (P.group.probe a (mem_union_left _ ha)).use.demand_inj
        (P.group.probe y (mem_union_left _ hy)).use h.feasible he
    rw [remove,ite_eq_left hs,card_image_of_injOn hi,hs.1.2.2.2.1.1]
    simp [bit,hs]
  simp [remove,hs,bit]

theorem inserted (c : V → Bool) :
    ((P.insertSpoke c).card : ℚ) = bit (P.switch c) := by
  by_cases hs : P.switch c
  · obtain ⟨a,y,_,he,hf,hh⟩ := P.pair h hs
    simp only [insertSpoke,ite_eq_left hs,hh,image_insert,image_singleton,he,hf]
    rw [eq_swap (a := y) (b := a)]
    simp [bit,hs]
  simp [insertSpoke,hs,bit]

theorem switched (hs : P.switch c) (ha : a ∈ P.L) :
    s(D.b,D.x) ∈ P.edges true c ∧ Simultaneous c (demandAt D a) s(D.b,D.x) ∧
    (∃ f r, C.NamedSpoke (demandAt D a) f r ∧ Simultaneous c (demandAt D a) f ∧
      f ∈ P.insertSpoke c) ∧
    ∀ T, C.BasicSpoke (demandAt D a) T → ¬Disjoint T (P.insertSpoke c) := by
  obtain ⟨u,y,_,he,hf,hh⟩ := P.pair h hs
  have ht : D.tip a ∈ P.L := by
    rw [hh] at ha ⊢
    rcases mem_insert.mp ha with rfl|ha
    · simp [he]
    obtain rfl := mem_singleton.mp ha
    simp [hf]
  have hb : P.B.Nonempty := card_pos.mp (by rw [hs.1.2.2.2.1.2.2]; decide)
  obtain ⟨_,H,_,hx,_⟩ := P.group.simultaneous h ha ht rfl hb hs.2
  have hp : s(D.tip a,a) ∈ P.insertSpoke c := by
    rw [insertSpoke,ite_eq_left hs,eq_swap]
    exact mem_image_of_mem _ ha
  obtain ⟨z,hz⟩ := hb
  refine ⟨P.light_hit hz ((activation D z c).mp ⟨hs.2.1.1,hs.2.1.2 z (mem_union_right _ hz)⟩),
    (activation D a c).mp ⟨hs.2.1.1,hs.2.1.2 a (mem_union_left _ ha)⟩,⟨_,_,H,hx,hp⟩,?_⟩
  intro T hT
  rw [(P.group.probe a (mem_union_left _ ha)).sole hT H.basic]
  exact not_disjoint_iff.mpr ⟨_,by simp,hp⟩

end TicketPortfolio
end
end Tuza.ColorPlan

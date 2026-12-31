import Tuza.Draft21Retain

/-! §21. Register all light and conditional uses together, including
their exact sum of role charges. The new rows do not trigger any
switches, and each has a different contact from every row registered
by another single. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


abbrev Slots := Σ i : B, (A.row i).ticket.contacts

def note (j : A.Slots) : C.Nomination := (A.row j.1).ticket.request j.2

theorem amount : ∑ j : A.Slots, (A.note j).role.rate = A.Fee :=
  Fintype.sum_sigma _

theorem simple (j : A.Slots) : (A.note j).role ≠ .both ∧ (A.note j).role ≠ .prime ∧
    (A.note j).paired = false := by
  obtain ⟨hr,hp⟩ := (A.row j.1).roles j.2
  exact ⟨((A.row j.1).roles.safe j.2).1,by unfold note; rcases hr with he|he <;> simp [he],hp⟩

include h in
theorem note_inj : Function.Injective (fun j => (A.note j).contact) := by
  rintro ⟨i,a⟩ ⟨k,b⟩ he
  let P i := (A.row i).ticket
  change ((P i).request a).contact = ((P k).request b).contact at he
  have hi : i = k := Subtype.ext (X.entry.injective (((P i).request a).owner h.feasible
    (P i).single ((P i).demand a) (P k).single ((P k).demand b)
    (he.symm ▸ ((P k).request b).mem_demand)))
  subst k
  rw [(P i).id,(P i).id] at he
  obtain rfl := Subtype.ext he
  rfl

variable {J : Type*} (D : C.TicketSheet J)

structure Registered : Prop where
  recorded : ∀ a : A.Slots, ∃ j, D.row j = A.note a
  untouched : ∀ i : B, ∀ j, (D.row j).role = .both → (D.row j).demand ∉ X.entry i

theorem Registered.due {D : C.TicketSheet J} {A : X.DraftFamily K B}
    (H : A.Registered D) {i : B} {b : Bool} {c : V → Bool}
    (hd : (A.row i).ticket.Due T b c) :
    ∃ j, T = (D.row j).contact ∧ (D.row j).required b c := by
  obtain ⟨l,he,hr⟩ := hd
  obtain ⟨j,hj⟩ := H.recorded ⟨i,l⟩
  exact ⟨j,by rw [hj]; exact he,by rw [hj]; exact hr⟩

variable (hd : ∀ i : B, ∀ j, (D.row j).demand ∉ X.entry i)
include h hd in
theorem apart (i : A.Slots) (j : J) : (A.note i).contact ≠ (D.row j).contact := by
  intro he
  have he' := (D.row j).own_demand h.feasible (X.entry_single i.1)
    ((A.row i.1).ticket.demand i.2) (he ▸ (A.note i).mem_demand)
  exact hd i.1 j (he' ▸ (A.row i.1).ticket.demand i.2)

def merge : C.TicketSheet (A.Slots ⊕ J) where
  row := Sum.elim A.note D.row
  distinct := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (A.note_inj h he)
    · exact (A.apart h D hd i j he).elim
    · exact (A.apart h D hd j i he.symm).elim
    exact congrArg Sum.inr (D.distinct he)
  b := D.b
  x := D.x
  ne := D.ne
  base := D.base

include h hd

theorem registered : A.Registered (A.merge h D hd) := by
  refine ⟨fun i => ⟨.inl i,rfl⟩,?_⟩
  rintro i (a|j) hr
  · exact ((A.simple a).1 hr).elim
  exact hd i j

theorem merge_separate (H : D.Separate) : (A.merge h D hd).Separate := by
  rintro (i|i) (j|j) hi hj
  · exact ((A.simple i).1 hi).elim
  · exact ((A.simple i).1 hi).elim
  · exact ((A.simple j).1 hj).elim
  exact H i j hi hj

variable [Fintype J]
theorem merge_amount :
    ∑ i, ((A.merge h D hd).row i).role.rate = A.Fee + ∑ j, (D.row j).role.rate := by
  rw [Fintype.sum_sum_type,←A.amount]
  rfl

end DraftFamily
end
end Tuza.ColorPlan.RegularIndex

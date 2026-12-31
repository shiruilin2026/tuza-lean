import Tuza.Draft19Full

/-! ## Combining the ticket sites of disjoint classes without merging their prices -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
variable {E U : Finset (Edges V)}
    (P : ∀ i : E, C.TicketSite i.val) (Q : ∀ i : U, C.TicketSite i.val)

def splice (i : ↥(E ∪ U)) : C.TicketSite i.val :=
  if he : i.val ∈ E then P ⟨_,he⟩ else Q ⟨_,(mem_union.mp i.property).resolve_left he⟩

theorem splice_left (i : E) :
    splice P Q ⟨i.val,mem_union_left _ i.property⟩ = P i := by
  simp [splice,i.property]

theorem splice_right (hd : Disjoint E U) (i : U) :
    splice P Q ⟨i.val,mem_union_right _ i.property⟩ = Q i := by
  have hh : i.val ∉ E := fun hi => disjoint_left.mp hd hi i.property
  simp [splice,hh]

theorem splice_fees (hd : Disjoint E U) :
    (∑ i, (splice P Q i).fee) = (∑ i, (P i).fee) + ∑ i, (Q i).fee := by
  let f (S : Edges V) := if ht : S ∈ E ∪ U then (splice P Q ⟨S,ht⟩).fee else 0
  have h₁ : (∑ i, (splice P Q i).fee) = ∑ S ∈ E ∪ U, f S := by
    rw [←sum_coe_sort _ f]
    exact sum_congr rfl fun i _ => by simp only [f,dite_eq_left i.property]
  have h₂ : (∑ i, (P i).fee) = ∑ S ∈ E, f S := by
    rw [←sum_coe_sort _ f]
    exact sum_congr rfl fun i _ => by simp [f,splice_left]
  have h₃ : (∑ i, (Q i).fee) = ∑ S ∈ U, f S := by
    rw [←sum_coe_sort _ f]
    exact sum_congr rfl fun i _ => by simp [f,splice_right P Q hd]
  rw [h₁,h₂,h₃,sum_union hd]

theorem splice_all {p : C.Nomination → Prop} (hp : ∀ i j, p ((P i).request j))
    (hq : ∀ i j, p ((Q i).request j)) :
    ∀ i j, p ((splice P Q i).request j) := by
  intro i
  unfold splice
  by_cases he : i.val ∈ E
  · rw [dite_eq_left he]
    exact hp _
  rw [dite_eq_right he]
  exact hq _

theorem splice_due_left {i : E} {b c} (ht : (P i).Due T b c) :
    ∃ j, (splice P Q j).Due T b c := by
  refine ⟨⟨i.val,mem_union_left _ i.property⟩,?_⟩
  rw [splice_left]
  exact ht

theorem splice_due_right (hd : Disjoint E U) {i : U} {b c} (ht : (Q i).Due T b c) :
    ∃ j, (splice P Q j).Due T b c := by
  refine ⟨⟨i.val,mem_union_right _ i.property⟩,?_⟩
  rw [splice_right P Q hd]
  exact ht

end
end Tuza.ColorPlan.Draft19

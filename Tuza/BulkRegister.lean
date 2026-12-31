import Tuza.MarkEmbed
import Tuza.ScarceBasicTail

/-! # One register for the free light uses and the nonreciprocal contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets
variable {p q d t b : Sym2 V} {U W Z : Edges V}


namespace TicketSheet
variable {J : Type*} [Fintype J] (A : C.TicketSheet J)

def Unpaired := (∀ j, (A.row j).role ≠ .both) ∧
  (∀ j, (A.row j).role = .prime → (A.row j).paired = false)

omit [Fintype J] in
theorem Unpaired.separate {A : C.TicketSheet J} (H : A.Unpaired) : A.Separate :=
  fun j _ h _ _ => False.elim (H.1 j h)

theorem Unpaired.ready {A : C.TicketSheet J} (H : A.Unpaired) (Y : C.MarkBuy) :
    A.ready A.plain Y :=
  fun _ _ j ht => False.elim (H.1 j ht.1)

theorem Unpaired.none_alone {A : C.TicketSheet J} (H : A.Unpaired)
    (hf : IsFeasible (triangles G) F) (j : J) : ¬ A.alone hf A.plain j := by
  intro ha
  exact Bool.false_ne_true ((H.2 j ha.1).symm.trans (A.individual j hf A.plain ha))

theorem Unpaired.zero {A : C.TicketSheet J} (H : A.Unpaired)
    (hf : IsFeasible (triangles G) F) : (A.register hf A.plain).individuals = 0 := by
  apply sum_eq_zero
  intro i _
  have hn : ¬ (A.portfolio hf A.plain i).pairedMode := by
    intro hp
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hp.2.2.1
    obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i).mp ha
    exact H.none_alone hf j ⟨hr,hp⟩
  exact ite_eq_right hn

end TicketSheet

namespace RegularIndex
variable (X : C.RegularIndex) {K : C.BlockKit} (B : WeakBatch K)
    (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i))

abbrev Stubs := Σ i : U, (R i).contacts
def stub (j : X.Stubs U R) := (R j.1).request j.2

def Flat := ∀ i ∈ U, ∀ j, ((R i).request j).role ≠ .both ∧ ((R i).request j).paired = false

theorem stub_fee : (∑ j, (X.stub U R j).role.rate) = ∑ i ∈ U, (R i).fee := by
  rw [← sum_coe_sort U (fun i => (R i).fee)]
  exact Fintype.sum_sigma _

include h

theorem stub_injective : Function.Injective fun j => (X.stub U R j).contact := by
  rintro ⟨i,a⟩ ⟨k,b⟩ he
  change ((R i).request a).contact = ((R k).request b).contact at he
  have hi : i = k := Subtype.ext (X.entry.injective (((R i).request a).owner h.feasible
    (R i).single ((R i).demand a) (R k).single ((R k).demand b)
    (he.symm ▸ ((R k).request b).mem_demand)))
  subst k
  rw [(R i).id,(R i).id] at he
  obtain rfl := Subtype.ext he
  rfl

theorem stub_sheet (H : X.Flat U R) (ho : ∀ i ∈ U, X.entry i ∉ B.sites) :
    ∃ A : C.TicketSheet (X.Stubs U R ⊕ B.lights), A.Unpaired ∧
      (∀ j, A.row (.inl j) = X.stub U R j) ∧
      ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light := by
  obtain ⟨A,hr,hl⟩ := B.with_lights h.feasible (X.stub U R) (X.stub_injective h U R)
    (fun j => B.elsewhere h.feasible _ j (R j.1).single ((R j.1).demand j.2) (ho _ j.1.property))
  refine ⟨A,⟨?_,?_⟩,hr,hl⟩
  · rintro (j|j)
    · rw [hr]; exact (H _ j.1.property j.2).1
    simp [(hl j).2]
  rintro (j|j)
  · rw [hr]; exact fun _ => (H _ j.1.property j.2).2
  simp [(hl j).2]

end RegularIndex
end
end Tuza.ColorPlan

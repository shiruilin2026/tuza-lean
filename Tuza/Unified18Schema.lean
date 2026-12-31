import Tuza.Unified18Service
import Tuza.Joint18Install

/-! # One sheet for the D′ cohort, the ordinary nominations and the weak lights -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (h : IsOptimal (triangles G) F)
    (E : C.PrimeBatch J) {ι : Type*} (N : ι → C.Nomination)

abbrev Line (B : WeakBatch K) (J ι : Type*) := (J ⊕ ι) ⊕ B.lights

def loc (B : WeakBatch K) (ι : Type*) (j : J) : B.Line J ι := .inl (.inl j)

omit [Fintype J] in
theorem loc_inj : Function.Injective (B.loc (J := J) ι) :=
  fun _ _ he => Sum.inl.inj (Sum.inl.inj he)

structure Schema (A : C.TicketSheet (B.Line J ι)) : Prop where
  prime : ∀ j, A.row (B.loc ι j) = E.row h j
  other : ∀ k, A.row (.inl (.inr k)) = N k
  light : ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light
  standard : ∀ k, (N k).role ≠ .prime
  fixed : A.NoBoth

theorem assemble (ho : ∀ j, E.single j ∉ B.sites)
    (hn : Function.Injective fun k => (N k).contact)
    (hl : ∀ k, (N k).contact ∉ B.lights)
    (hd : ∀ j k, E.contact j ≠ (N k).contact)
    (hp : ∀ k, (N k).role ≠ .prime) (hf : ∀ k, (N k).role ≠ .both) :
    ∃ A : C.TicketSheet (B.Line J ι), B.Schema h E N A := by
  let R := Sum.elim (E.row h) N
  have hi : Function.Injective fun j => (R j).contact := by
    rintro (j|j) (k|k) he
    · change (E.row h j).contact = (E.row h k).contact at he
      rw [E.row_contact,E.row_contact] at he
      exact congrArg Sum.inl (E.contact_inj h he)
    · exact (hd j k ((E.row_contact h j).symm.trans he)).elim
    · exact (hd k j ((E.row_contact h k).symm.trans he.symm)).elim
    exact congrArg Sum.inr (hn he)
  have hx (j) : (R j).contact ∉ B.lights := by
    cases j with
    | inl j =>
      exact B.elsewhere h.feasible (E.row h) j (E.rule j).single
        (E.demand h j (E.row_contact h j)) (ho j)
    | inr j => exact hl j
  obtain ⟨A,ha,hb⟩ := B.with_lights h.feasible R hi hx
  refine ⟨A,fun j => ha (.inl j),fun k => ha (.inr k),hb,hp,?_⟩
  rintro ((j|j)|j)
  · rw [ha]
    change (E.row h j).role ≠ .both
    rw [E.row_prime]
    decide
  · rw [ha]; exact hf j
  rw [(hb j).2]
  decide

end WeakBatch

end
end Tuza.ColorPlan


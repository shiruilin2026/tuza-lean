import Tuza.Joint18Maximal

/-! # Combining selected D′ sites with an existing register of all other classes -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

variable {M : Type*} [Fintype M] (A : C.TicketSheet M)
    (hn : ∀ j, (A.row j).role ≠ .prime)
    (hd : ∀ i j, B.contact i ≠ (A.row j).contact)
    {X : C.MarkBuy}

omit [Fintype J] [Fintype M] in
include h in
theorem apart (hu : ∀ i j, (A.row j).demand ∉ B.single i) :
    ∀ i j, B.contact i ≠ (A.row j).contact := by
  intro i j he
  exact hu i j (B.demand h i he.symm)

def merge : C.TicketSheet (J ⊕ M) where
  row := Sum.elim (B.row h) A.row
  distinct := by
    rintro (i|i) (j|j) he
    · change (B.row h i).contact = (B.row h j).contact at he
      rw [B.row_contact,B.row_contact] at he
      rw [B.contact_inj h he]
    · exact (hd i j ((B.row_contact h i).symm.trans he)).elim
    · exact (hd j i ((B.row_contact h j).symm.trans he.symm)).elim
    exact congrArg Sum.inr (A.distinct he)
  b := A.b
  x := A.x
  ne := A.ne
  base := A.base

include h hd

omit [Fintype M] in
theorem merge_separate (hs : A.Separate) : (B.merge h A hd).Separate := by
  rintro (i|i) (j|j) hi hj
  · change (B.row h i).role = .both at hi
    rw [B.row_prime] at hi
    contradiction
  · change (B.row h i).role = .both at hi
    rw [B.row_prime] at hi
    contradiction
  · change (B.row h j).role = .both at hj
    rw [B.row_prime] at hj
    contradiction
  exact hs i j hi hj

theorem merge_ready (hx : A.ready A.plain X) :
    (B.merge h A hd).ready (B.merge h A hd).plain X := by
  intro σ c
  rintro (i|i) hi
  · have hp : (B.row h i).role = .both := hi.1
    rw [B.row_prime] at hp
    contradiction
  exact hx σ c i hi

theorem merge_safe {T : Edges V} {σ : C.B → Fin 3} (hx : A.safe A.plain X b σ c T) :
    (B.merge h A hd).safe (B.merge h A hd).plain X b σ c T := by
  cases b
  · exact hx
  obtain ⟨e,he,hm,hc⟩ := hx
  refine ⟨e,he,hm,?_⟩
  rintro (i|i) hi
  · have hp : (B.row h i).role = .both := hi.1
    rw [B.row_prime] at hp
    contradiction
  exact hc i hi

include hn

theorem merge_pairing :
    ∃ P : (B.merge h A hd).Pairing B.pairs, P.request = Subtype.val := by
  have hf (j) (hj : j ∈ (B.merge h A hd).pairedRows) : ∃ i, Sum.inl i = j := by
    cases j with
    | inl i => exact ⟨i,rfl⟩
    | inr i => exact (hn i (mem_filter.mp (mem_filter.mp hj).1).2).elim
  obtain ⟨P,hp,_⟩ := B.install h (B.merge h A hd) Sum.inl Sum.inl_injective (fun i => rfl) hf
  exact ⟨P,hp⟩

theorem merge_left :
    (B.merge h A hd).unpairedRows = B.singlesLeft.image Sum.inl := by
  ext j
  cases j with
  | inl i =>
    rw [TicketSheet.unpairedRows,mem_filter,TicketSheet.primes,mem_filter]
    change (_ ∧ (B.row h i).role = .prime) ∧ (B.row h i).paired ≠ true ↔ _
    rw [Ne,B.row_paired]
    simp [B.row_prime,singlesLeft]
  | inr i =>
    rw [TicketSheet.unpairedRows,mem_filter,TicketSheet.primes,mem_filter]
    change (_ ∧ (A.row i).role = .prime) ∧ _ ↔ _
    simp [hn i]

end PrimeBatch

end
end Tuza.ColorPlan


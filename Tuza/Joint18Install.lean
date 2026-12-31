import Tuza.Joint18Rows

/-! # The canonical maximal matching embeds in any larger released-base sheet -/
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
    (p : J → M) (hp : Function.Injective p) (hr : ∀ i, A.row (p i) = B.row h i)
    (hf : ∀ m ∈ A.pairedRows, ∃ i, p i = m)

include h hp hr hf in
theorem install :
    ∃ P : A.Pairing B.pairs, P.request = Subtype.val ∧
      ∀ T, P.left T = p (B.ends h T).left ∧ P.right T = p (B.ends h T).right := by
  have hinj : Function.Injective
      (Sum.elim (fun T => p (B.ends h T).left) (fun T => p (B.ends h T).right)) := by
    have he : Sum.elim (fun T => p (B.ends h T).left) (fun T => p (B.ends h T).right) =
        p ∘ B.index h := by ext t; cases t <;> rfl
    rw [he]
    exact hp.comp (B.index_inj h)
  have hall (m) (hm : m ∈ A.pairedRows) :
      (∃ T, p (B.ends h T).left = m) ∨ ∃ T, p (B.ends h T).right = m := by
    obtain ⟨i,rfl⟩ := hf m hm
    have hi := (mem_filter.mp hm).2
    rw [hr,B.row_paired] at hi
    obtain ⟨t,ht⟩ := (B.indexed h i).mpr hi
    cases t with
    | inl T => exact .inl ⟨T,congrArg p ht⟩
    | inr T => exact .inr ⟨T,congrArg p ht⟩
  let P : A.Pairing B.pairs := ⟨_,_,hinj,hall,
    fun T => (B.ends h T).source.r,fun T => (B.ends h T).source.u,
    fun T => (B.ends h T).source.w,fun T => (B.ends h T).source.v,
    fun T => (B.ends h T).source.z,fun T => (B.ends h T).source.pair,
    by intro T; rw [hr]; exact B.row_aligned h (.inl T),
    by intro T; rw [hr]; exact B.row_aligned h (.inr T)⟩
  exact ⟨P,funext (fun T => (B.ends h T).basic),fun T => ⟨rfl,rfl⟩⟩

include h in
theorem sheet : ∃ A : C.TicketSheet J, A.row = B.row h := by
  apply TicketSheet.make h.feasible
  intro i j he
  apply B.contact_inj h
  exact (B.row_contact h i).symm.trans (he.trans (B.row_contact h j))

include h in
theorem left_over {A : C.TicketSheet J} (ha : A.row = B.row h) :
    A.unpairedRows = B.singlesLeft := by
  ext j
  simp [TicketSheet.unpairedRows,TicketSheet.primes,singlesLeft,ha,B.row_prime h,B.row_paired h]

include h in
theorem count : 2 * B.pairs.card + B.singlesLeft.card = Fintype.card J := by
  obtain ⟨A,ha⟩ := B.sheet h
  obtain ⟨P,_,_⟩ := B.install h A id Function.injective_id (by simp [ha])
    (fun j _ => ⟨j,rfl⟩)
  have he := P.pair_count
  rw [Fintype.card_coe] at he
  rw [← he,← B.left_over h ha,TicketSheet.unpairedRows,TicketSheet.pairedRows,
    card_filter_add_card_filter_not]
  simp [TicketSheet.primes,ha,B.row_prime h]

end PrimeBatch

end
end Tuza.ColorPlan


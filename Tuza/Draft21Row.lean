import Tuza.Draft21Cases
import Tuza.DuoFraction

/-! Section 21. Select the two-singleton payments before any vertex
bits or activation tests. The charged amount includes the precise
ticket debit. Section 21 needs at most two permissions. We also
allow the third request of the different-red case in Section 17. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

open scoped Classical

structure DraftRow (K : C.BlockKit) (S : Edges V) where
  offer : Offer
  requests : Finset (Edges V)
  short : requests.card ≤ 3
  duties : ∀ T ∈ requests, C.DraftDuty S T offer
  ticket : C.TicketSite S
  roles : ticket.DuoRoles
  pay : C.MarkBuy
  local_heads : ∀ σ, Cut.Reads 21 (pay true σ)
  amount : markBill (C := C) pay + ticket.fee + requests.card * offer.price ≤ 86
  protects : ∀ b σ c T e k, C.Incidence S T e k →
    (¬C.Dispensable S T ∨ k ∉ extended G F) → ¬K.secured b σ c T →
    Disjoint T (pay b σ c) → ticket.Due T b c ∨ (b = true ∧ T ∈ requests)

theorem BlockKit.DraftOutcome.row (A : K.DraftOutcome S) : Nonempty (DraftRow K S) := by
  cases A with
  | stop H =>
    obtain ⟨R,Y,hR,hl,hp,hc⟩ := H
    exact ⟨⟨.standard,∅,by simp,by simp,R,hR,Y,hl,by simpa using hp,
      fun b σ c T d k I hd hn hs => .inl ((hc b σ c T d k I hd hn hs).resolve_right id)⟩⟩
  | @one T o A H =>
    obtain ⟨R,Y,hR,hl,hp,hc⟩ := H
    refine ⟨⟨o,{T},by simp,by simpa using A,R,hR,Y,hl,by simpa using hp,?_⟩⟩
    simpa only [halfRequest,mem_singleton] using hc
  | @two T U o A B H =>
    obtain ⟨R,Y,hR,hl,hp,hc⟩ := H
    refine ⟨⟨o,{T,U},card_le_two.trans (by decide),?_,R,hR,Y,hl,?_,?_⟩⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl|hh
      · exact A
      exact (mem_singleton.mp hh).symm ▸ B
    · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_)) hp
      · exact_mod_cast (card_le_two : ({T,U} : Finset _).card ≤ 2)
      · unfold Offer.price
        positivity
    intro b σ c W e k I hd hn hs
    refine (hc b σ c W e k I hd hn hs).imp_right ?_
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

namespace DraftRow
variable (A : DraftRow K S)

/-- A basic contact whose other end belongs to a single cannot have
become a released-base ticket. In particular, whenever it is not
quoted, the local purchases actually hit it. -/
theorem paid_unquoted (hf : IsFeasible (triangles G) F) (J : C.PriorityJoin S R e f r)
    (hn : R ≠ S) {b : Bool} (ht : ¬K.secured b σ c {e,f,r})
    (hq : b = false ∨ ({e,f,r} : Edges V) ∉ A.requests) :
    ¬Disjoint ({e,f,r} : Edges V) (A.pay b σ c) := by
  intro hd
  rcases A.protects b σ c _ _ _ (J.incidence hf) (.inr J.outer) ht hd with
    ⟨j,he,_⟩|⟨hb,hr⟩
  · have hm : f ∈ (A.ticket.request j).contact := by rw [← he]; simp
    exact hn ((A.ticket.request j).owner hf J.left (A.ticket.demand j) J.right J.second hm).symm
  exact hq.elim (fun hh => Bool.false_ne_true (hh.symm.trans hb)) (fun hh => hh hr)

end DraftRow

namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (B : Finset (Fin (singleCount F)))

structure DraftFamily where
  row : ∀ i : B, DraftRow K (X.entry i.val)

include h hi in
theorem draft_family
    (hb : ∀ i ∈ B, (∃ e f g r s, C.ShortDuo (X.entry i) e f g r s) ∧
      ¬C.DuoPrime (X.entry i) ∧ ¬∃ T R, C.PatternP (X.entry i) T R) :
    Nonempty (X.DraftFamily K B) := by
  refine ⟨⟨fun i => Classical.choice ?_⟩⟩
  obtain ⟨⟨_,_,_,_,_,D⟩,hp,hm⟩ := hb _ i.property
  exact (D.draft_outcome h hi K hp hm).row

end RegularIndex
end
end Tuza.ColorPlan


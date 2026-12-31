import Tuza.Direct20WireOriginal

/-! ## Sections 17 and 21. Individual prices when the third list grows

At the three-contact row of Section 17 the first long contact itself
is dispensable. Only the other two contacts may need 10.75. When J
is marked all three relaxed prices fit. -/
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

/-- Raise the 9-unit allowance precisely for a dispensable recipient. -/
def recipientOffer (C : ColorPlan G F) (S T : Edges V) (o : Offer) : Offer :=
  if o = .standard ∧ ∃ R e f r, C.PriorityJoin S R e f r ∧ T = {e,f,r} ∧ C.Dispensable R T
    then .dispensableX else o

theorem recipientOffer.guard (J : C.PriorityJoin S R e f r) (ht : T = {e,f,r})
    (ho : C.recipientOffer S T o = .standard) : ¬C.Dispensable R T := by
  unfold recipientOffer at ho
  split at ho
  · contradiction
  rename_i hn
  exact fun hd => hn ⟨ho,R,e,f,r,J,ht,hd⟩

include h hi in
theorem recipientOffer.local_disp (hd : C.Dispensable S T) :
    C.recipientOffer S T .standard = .standard := by
  unfold recipientOffer
  apply ite_eq_right
  rintro ⟨_,R,e,f,r,J,_,hd'⟩
  exact (J.common h.feasible).ne (assign h hi J.left J.right hd hd')

theorem recipientOffer.max_price (C : ColorPlan G F) (S T : Edges V) :
    (C.recipientOffer S T .standard).price ≤ 43/4 := by
  unfold recipientOffer
  split <;> decide +kernel

theorem DraftDuty.adjusted (H : C.DraftDuty S T o) :
    C.DraftDuty S T (C.recipientOffer S T o) := by
  unfold recipientOffer
  split
  · rename_i hg
    obtain ⟨rfl,_⟩ := hg
    obtain ⟨e,he,ht,_⟩ := H.duty.basic
    obtain ⟨f,hf,p,r,P,hT,ha⟩ := H.side
    exact ⟨⟨⟨e,he,ht,.inl (by decide +kernel)⟩,H.duty.partner⟩,
      f,hf,p,r,P,hT,.inr (ha.resolve_left (by decide))⟩
  exact H

namespace DraftRow
variable (A : DraftRow K S)

abbrev offerAt (T : Edges V) := C.recipientOffer S T A.offer

def Funded := markBill (C := C) A.pay + A.ticket.fee +
    (∑ T ∈ A.requests, (A.offerAt T).price) ≤ 86

theorem plan (H : A.Funded) :
    K.DraftPlan S (fun b T => b = true ∧ T ∈ A.requests)
      (∑ T ∈ A.requests, (A.offerAt T).price) :=
  ⟨A.ticket,A.pay,A.roles,A.local_heads,H,A.protects⟩

theorem guardedAt (J : C.PriorityJoin S R e f r) (ht : T = {e,f,r})
    (ho : A.offerAt T = .standard) : ¬C.Dispensable R T :=
  recipientOffer.guard J ht ho

variable {A}

theorem Guarded.eq_offer (H : A.Guarded) (ht : T ∈ A.requests) : A.offerAt T = A.offer := by
  unfold offerAt recipientOffer
  apply ite_eq_right
  rintro ⟨ho,R,e,f,r,J,hT,hd⟩
  exact H T ht ho R e f r J hT hd

theorem Guarded.funded (H : A.Guarded) : A.Funded := by
  have he := sum_congr (s₁ := A.requests) rfl
    (fun T hT => congrArg Offer.price (H.eq_offer hT))
  unfold Funded
  rw [he]
  simpa using A.amount

include h hi in
theorem transferAt (A : DraftRow K S) (hT : T ∈ A.requests)
    (hp : (A.offerAt T).price ≤ 9) (J : C.PriorityJoin S R e f r) (ht : T = {e,f,r}) :
    ¬ C.Dispensable R T ∧ ∀ k, ¬ C.DoubleLinked R f k ∧ ¬ C.MultipleHigh R f k r := by
  have D : C.DraftDuty S T (A.offerAt T) := (A.duties T hT).adjusted
  have hn : A.offerAt T ≠ .relaxed := by
    intro ho
    rw [ho] at hp
    exact (by decide +kernel : ¬ Offer.relaxed.price ≤ 9) hp
  refine ⟨?_,fun _ => ⟨D.no_linked h hi J ht hn,D.no_high h hi J ht hn⟩⟩
  rcases lt_or_eq_of_le hp with hq|hq
  · exact (D.cheap_protected h hi J ht hq).1
  refine A.guardedAt J ht ?_
  revert hq
  cases A.offerAt T <;> decide +kernel

end DraftRow

namespace RegularIndex.Draft14.Direct20.Wire
variable {X : C.RegularIndex}

include h hi in
theorem chargeAt (W : Wire X) (z : Call X T) (A : DraftRow K (X.entry z.i))
    (hT : T ∈ A.requests) : W.charge h T ≤ (A.offerAt T).price :=
  W.duty h hi z (A.duties T hT).adjusted (A.guardedAt z.joined z.eq)

end RegularIndex.Draft14.Direct20.Wire

end
end Tuza.ColorPlan

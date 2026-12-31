import Tuza.Draft21Pool
import Tuza.SharedTicketsAccount

/-! §21. Retain the local heads hits during the switches of §18.
For the purpose of a single's own incidences one can always record
a payment on the single instead of the opposite old edge.  The
uniqueness of this choice is the exchange lemma on common partners.
It depends only on the original graph. -/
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
namespace DraftRow

def preferred (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (S : Edges V)
    (p : Sym2 V) : Sym2 V :=
  if H : p ∉ S ∧ p ∈ occupied F ∧
      ∃ e ∈ S, ∃ r, r ∉ extended G F ∧ {e,p,r} ∈ triangles G
  then H.2.2.choose else p

include h in
theorem preferred_eq (hs : {S} ∈ F) (he : e ∈ S) (hp : p ∈ occupied F)
    (hps : p ∉ S) (ho : r ∉ extended G F) (ht : {e,p,r} ∈ triangles G) :
    preferred G F S p = e := by
  unfold preferred
  split
  case isFalse hh => exact (hh ⟨hps,hp,e,he,r,ho,ht⟩).elim
  case isTrue H =>
    obtain ⟨hx,q,hq,hu⟩ := H.2.2.choose_spec
    by_cases hh : q = r
    · subst q
      rw [insert_comm _ p] at hu ht
      exact partner_of_same_red hu ht
    by_contra hn
    exact h.no_common_partner_edge hs hx he hn hps
      (fun hz => hq (mem_union_left _ hz)) (fun hz => ho (mem_union_left _ hz)) hh hu ht

def record (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (S : Edges V)
    (coin : Bool) (X : Edges V) : Edges V :=
  if coin then X.image (preferred G F S) else X

theorem record_bill {Y : C.MarkBuy} {u : C.MarkTally} {d : ℕ} {a : ℝ}
    (S : Edges V) (hy : C.MarkBound Y u d a) :
    C.MarkBound (fun b σ c => record G F S b (Y b σ c)) u d a := by
  refine ⟨fun b σ c => le_trans ?_ (hy.upper b σ c), hy.terms⟩
  apply Nat.cast_le.mpr
  cases b
  · exact le_rfl
  exact card_image_le

include h in
theorem record_hit (hs : {S} ∈ F) (I : C.Incidence S T e k)
    (hn : ¬ K.secured true σ c T) {X : Edges V} (hx : ¬Disjoint T X) :
    ∃ a ∈ T, a ∈ record G F S true X ∧ (a ∈ S ∨ a ∉ extended G F) := by
  obtain ⟨p,hp,r,rfl,_,_,_,ho⟩ := Tuza.Requests.uncovered K true σ c I hn h.feasible
  have he := I.2.2.1
  have hout := ho rfl
  have hp' : p ∈ occupied F := in_old_support (mem_sdiff.mp hp).1
  have hps := C.tagged_partner_out h.feasible hs he I.1 (a := r) (.inl ⟨hout,rfl⟩)
  have hpe := preferred_eq h hs he hp' hps hout I.1
  obtain ⟨x,hm,hx'⟩ := not_disjoint_iff.mp hx
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨_,by simp, mem_image.mpr ⟨_,hx',by simp [preferred,he]⟩,.inl he⟩
  · exact ⟨_,by simp, mem_image.mpr ⟨_,hx',hpe⟩,.inl he⟩
  have hu : x ∉ occupied F := fun hh => hout (mem_union_left _ hh)
  exact ⟨_,by simp,mem_image.mpr ⟨_,hx',by simp [preferred,hu]⟩,.inr hout⟩

include h in
theorem record_safe {J : Type*} [Fintype J] {D : C.TicketSheet J}
    (U : D.Reserve) {Y : C.MarkBuy} {b : Bool}
    (hf : ∀ j, (D.row j).role = .both → (D.row j).demand ∉ S)
    (hs : {S} ∈ F) (I : C.Incidence S T e k) (hn : ¬ K.secured b σ c T)
    {X : Edges V} (hx : ¬Disjoint T X) (hy : record G F S b X ⊆ Y b σ c) :
    D.safe U Y b σ c T := by
  cases b
  · exact fun hd => hx (hd.mono_right hy)
  obtain ⟨a,ha,hx',hs'⟩ := record_hit h hs I hn hx
  refine ⟨a,ha,hy hx',fun j hj he => ?_⟩
  subst a
  rcases hs' with hq|hq
  · exact (hf j hj.1 hq).elim
  obtain ⟨Z,hZ,hm⟩ := (D.row j).single
  exact (hq (mem_union_left _ (IsFeasible.single_sub hZ hm))).elim

end DraftRow
end
end Tuza.ColorPlan

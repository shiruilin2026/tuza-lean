import Tuza.Direct20WireOffers

/-! ## §21. Dispensable recipients of basic requests

A non-rigid side witness at a dispensable join forces an exterior option
on a different edge with a different red. This excludes the marked and
spoke exceptions from the standard tariff. -/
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



def DraftRow.Guarded (A : DraftRow K S) : Prop :=
  ∀ T ∈ A.requests, A.offer = .standard →
    ∀ R e f r, C.PriorityJoin S R e f r → T = {e,f,r} → ¬C.Dispensable R T

include h hi in
theorem DraftRow.Guarded.indispensable {A : DraftRow K S} (H : A.Guarded)
    (hs : {S} ∈ F) (hr : {R} ∈ F) (hn : R ≠ S) (ht : T ∈ A.requests)
    (hm : ¬ Disjoint T R) (hp : A.offer.price ≤ 9) : ¬ C.Dispensable R T := by
  obtain ⟨e,f,r,J,he,H'⟩ := (A.duties _ ht).duty.contact h hi hs hr hn hm
  rcases H' with hq|hh
  · have ho : A.offer = .standard := by
      have ha := le_antisymm hp hq
      revert ha
      cases A.offer <;> decide +kernel
    exact H T ht ho _ _ _ _ J he
  exact hh.2.1

/-- The potential exception to a standard quote at the edge e. -/
def Bad21 (C : ColorPlan G F) (S : Edges V) (e r : Sym2 V) : Prop :=
  ∃ R f, C.PriorityJoin S R e f r ∧ ¬C.DuoRigid S e r ∧ C.Dispensable R {e,f,r}

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include h D

theorem guarded_of_no_bad {A : DraftRow K S}
    (H : ¬(C.Bad21 S e r ∨ C.Bad21 S f s)) : A.Guarded := by
  intro T ht ho R k p t J hT hd
  have hn := ((A.duties T ht).witness h J (hT.trans (insert_comm _ _ _))
    (J.common h.feasible).ne).resolve_left (by rw [ho];decide)
  apply H
  subst T
  have hk := J.first
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · obtain rfl := D.first.iff.mp (J.basic h.feasible)
    exact .inl ⟨_,_,J,hn,hd⟩
  · obtain rfl := D.second.iff.mp (J.basic h.feasible)
    exact .inr ⟨_,_,J,hn,hd⟩
  exact False.elim (D.no_third (J.basic h.feasible))

theorem bad_partner (H : C.Bad21 S e r) : C.OnlySingles S e := by
  obtain ⟨R,p,J,_,_⟩ := H
  intro T ht
  obtain rfl := card_le_one.mp D.count_first.le T ht _ ((J.incidence h.feasible).basic
    (J.basic h.feasible))
  exact ⟨R,J.right,(J.common h.feasible).ne.symm,not_disjoint_iff.mpr ⟨_,by simp,J.second⟩⟩

include hi

theorem bad_red (H : C.Bad21 S e r) (hb : C.BasicSpoke f T) : r = s := by
  obtain ⟨R,p,J,_,hd⟩ := H
  obtain ⟨_,_,A,_⟩ := D.short_spoke hb
  exact A.guard_red (J.common h.feasible) h hi J.outer hd (D.swap.other_empty h.feasible)

theorem bad_option (H : C.Bad21 S e r) :
    (∃ t, C.ExteriorOption f t ∧ t ≠ r) ∨ (∃ t, C.ExteriorOption g t ∧ t ≠ r) := by
  by_contra hr
  obtain ⟨R,p,J,hn,hd⟩ := H
  apply hn
  intro k a t B ht hb
  have hk := B.edge
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
  have hk' := hk.resolve_left B.other
  rcases hb with hb|⟨d,hc⟩
  · have hB : C.BasicSpoke k {k,a,t} := ⟨B.triangle,_,_,hb,ht,rfl⟩
    have hb' : C.BasicKey k t := ⟨ht,a,hb.nonbase,B.triangle⟩
    rcases hk' with rfl|rfl
    · exact (D.second.iff.mp hb').trans (D.bad_red h hi ⟨_,_,J,hn,hd⟩ hB).symm
    exact False.elim (D.no_third hb')
  by_contra hne
  have hB : C.SideBase S e k a d t := ⟨B.edge,B.other,B.triangle,hc,.inl ht⟩
  apply hr
  rcases hk' with rfl|rfl
  · exact .inl ⟨_,hB.exterior ht,hne⟩
  exact .inr ⟨_,hB.exterior ht,hne⟩

theorem good_of_unchanged (hf : C.baseTriangles f = ∅)
    (hg : ∀ q, C.BaseKey g q → q = r) : ¬C.Bad21 S e r := by
  intro hb
  rcases D.bad_option h hi hb with ⟨t,H,_⟩|⟨t,H,hn⟩
  · obtain ⟨p,d,hc,ht⟩ := H.triangle
    exact notMem_empty _ (hf ▸ C.mem_baseTriangles.mpr
      ⟨ht,p,d,t,hc,.inl H.1,rfl⟩)
  exact hn (hg _ H.2)

end ShortDuo

end
end Tuza.ColorPlan

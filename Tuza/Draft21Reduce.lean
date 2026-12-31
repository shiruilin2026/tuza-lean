import Tuza.Draft21Combined
import Tuza.Draft14Residual
import Tuza.Draft19Clients

/-! §21. Locate these sites in the actual residual class of §14.
In the exceptional D′ case construct a client of §19 directly,
including the shared-red payment and the exact list of duties. -/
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
include h in
theorem DuoPrime.client_partner (H : C.DuoPrime S) :
    ∃ A : Draft19.Client C S, SinglePartner F S A.request := by
  obtain ⟨e,f,g,r,s,D,H,he,hg,T,p,W,_⟩ := H
  have P : C.Primary e p r :=
    ⟨W.triad,C.single_nonbase h.feasible W.second W.right,D.first.basic.1⟩
  have hp : SinglePartner F S {e,p,r} :=
    ⟨_,W.second,W.ne.symm,not_disjoint_iff.mpr ⟨_,by simp,W.right⟩⟩
  obtain ⟨q,d,Q,ht⟩ := (show C.ExteriorOption g r from ⟨P.outer,H⟩).triangle
  have hu : {g,q,r} ∈ C.fullTriangles g :=
    C.mem_fullTriangles.mpr ⟨ht,_,Q.blue h.feasible,_,.inl P.outer,rfl⟩
  have hr : {g,q,r} ∈ C.exteriorBases g :=
    mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,Q,.inl P.outer,rfl⟩,
      r,by simp,P.outer⟩
  have hn : ({e,p,r} : Edges V) ≠ {g,q,r} := by
    intro hh
    have hm : g ∈ ({e,p,r} : Edges V) := by rw [hh]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with he'|he'|he'
    · exact D.eg he'.symm
    · exact W.ne (singleton_injective (h.feasible.owner D.single W.second
        (show g ∈ support {S} by simpa using D.third) (by rw [he']; simpa using W.right)))
    exact P.outer (he' ▸ mem_union_left _ (IsFeasible.single_sub D.single D.third))
  have hb : C.PayTogether {e,p,r} {g,q,r} r := by
    refine ⟨act e p,act g q,hn,by simp,by simp,Tuza.Requests.matched_red W.triad ht hn,?_⟩
    intro K b σ c
    exact ⟨fun hm => BlockKit.unpaid_act hm (C.single_edge_blue h.feasible D.single D.left)
      (C.single_edge_blue h.feasible W.second W.right),
      fun hm => BlockKit.unpaid_act hm (C.single_edge_blue h.feasible D.single D.third)
      (Q.blue h.feasible)⟩
  have L : C.PrimeRule S {e,p,r} {g,q,r} f e r := by
    refine ⟨D.single,D.right,D.left,P.basic,hp,(D.gap_lights h hg).1 _ hr,hb,?_⟩
    intro R u k I
    have ha := I.2.2.1
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inr (.inl (P.singleton D.count_first (he ▸ I.full)))
    · exact .inl rfl
    exact .inr (.inr (card_le_one.mp hg _ I.full _ hu))
  exact ⟨Draft19.exteriorClient h L D.ef,hp⟩

include h in
theorem DuoPrime.client (H : C.DuoPrime S) : Nonempty (Draft19.Client C S) := by
  obtain ⟨A,_⟩ := H.client_partner h
  exact ⟨A⟩

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
include D h hi

theorem residual_outcome
    (hp : ¬C.DuoPrime S) (hm : ¬∃ T R, C.PatternP S T R ∧ OpenTriad G F T ∧ OpenTriad G F R) : K.DraftOutcome S := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with hf|he
    · exact D.draft_vacant h hi K hg hf
    exact D.swap.draft_vacant h hi K hg he
  have hg' := nonempty_iff_ne_empty.mpr hg
  by_cases hrs : r = s
  case pos =>
    subst s
    by_cases hE : ∃ k, C.ExteriorOption g k
    · obtain ⟨k,H⟩ := hE
      by_cases he : ∃ a, C.BaseKey e a
      · obtain ⟨a,A⟩ := he
        exact D.draft_shared h hi K H A
      by_cases hf : ∃ a, C.BaseKey f a
      · obtain ⟨a,A⟩ := hf
        exact D.swap.draft_shared h hi K H A
      obtain ⟨T,R,H'⟩ := D.outer_pattern h H (D.unchanged h H he) (D.swap.unchanged h H hf)
      exact False.elim (hm ⟨T,R,H'⟩)
    exact D.draft_marks h hi K hg' (fun t ht => hE ⟨_,ht⟩)
  rcases D.different_cases h hrs hg' with H|H
  · exact D.draft_different h hi K H hp
  exact D.swap.draft_different h hi K H hp



end ShortDuo
end
end Tuza.ColorPlan

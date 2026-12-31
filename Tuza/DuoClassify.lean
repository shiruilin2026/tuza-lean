import Tuza.DuoSpokes

/-! # Exhausting the cases with exactly two singleton basic lists (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


theorem no_exterior_count (hs : {S} ∈ F) (he : e ∈ S)
    (hc : (C.exteriorBases e).card = 0) : ∀ a, ¬ C.ExteriorOption e a := by
  rw [←card_exteriorOptions hs he] at hc
  exact fun a ha => notMem_empty a (card_eq_zero.mp hc ▸ mem_exteriorOptions.mpr ha)

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
variable (M : C.ShortDuo S e f g r r) (H : C.ExteriorOption g k)
include M H h in
theorem outer_pattern (he : C.fullTriangles e = C.basicTriangles e)
    (hf : C.fullTriangles f = C.basicTriangles f) : ∃ T U, C.PatternP S T U ∧ OpenTriad G F T ∧ OpenTriad G F U := by
  obtain ⟨a, A⟩ := M.first.basic.primary
  obtain ⟨b, B⟩ := M.second.basic.primary
  have ht := M.basic_common h H A.basic
  have hu := M.swap.basic_common h H B.basic
  have hg := h.feasible.occupied_edges (IsFeasible.single_sub M.single M.third)
  refine ⟨_, _, ⟨ht, hu, _, _, hg, ⟨_, _, A.payment h B M.single M.left M.right M.ef⟩, ?_⟩, A.open_triad, B.open_triad⟩
  intro T p t I
  have hp := I.2.2.1
  rw [M.face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with hp|hp|hp
  · subst p
    exact .inr (.inl (A.singleton M.count_first (he ▸ I.full)))
  · subst p
    exact .inr (.inr (B.singleton M.swap.count_first (hf ▸ I.full)))
  exact .inl hp

include D h hi

theorem vacant_outcome (hg : C.fullTriangles g = ∅) (hn : ¬C.IndependentList S)
    (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card) :
    K.DuoOutcome S := by
  obtain ⟨q,H,B,_⟩ := D.empty_quote h hi K hg ho
  cases H with
  | zero he hf =>
    exfalso
    apply hn
    apply IndependentList.empty D hg
    intro p hp
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact no_exterior_count D.single D.left he
    · exact no_exterior_count D.single D.right hf
    intro a ha
    exact notMem_empty a (empty_options h.feasible hg ▸ mem_exteriorOptions.mpr ha)
  | oneSingle he hf A =>
    exact D.duo_one_bare h B.home_at hg A hf .relaxed (.inl (by decide +kernel))
      (by rw [he]; decide +kernel)
  | oneSpoke he hf A => exact D.single_probe h K hg A he hf
  | two he hf A =>
    exact D.duo_one_bare h B.home_at hg A hf .standard (.inl (by decide +kernel))
      (by rw [he]; decide +kernel)
  | large he hf A =>
    refine D.duo_one_bare h B.home_at hg A hf .large
      (.inr ⟨rfl,_,_,_,_,D,he⟩) ?_
    have hp : Offer.large.price = 6 := by decide +kernel
    linarith only [hp,duo_rate_cap (1 + (C.exteriorBases e).card)]
  | light he hf A J =>
    exact D.duo_light_bare h B.home_at hg A J .relaxed (.inl (by decide +kernel))
      (by rw [he,hf]; decide +kernel)
  | conditional he hf A =>
    rcases A with A|A
    · exact D.two_probes h K hg A he hf
    exact D.swap.two_probes h K hg A hf he
  | three he hf A J _ =>
    exact D.duo_light_bare h B.home_at hg A J .dispensableX (.inl (by decide +kernel))
      (by rw [he,hf]; decide +kernel)
  | four he hf A J ho =>
    obtain ⟨α,x,y,u,v,hS,_,_,M⟩ := ho
    exact D.duo_light_bare h B.home_at hg A J .doubled
      (.inr ⟨rfl,α,x,y,u,v,hS,M⟩) (by rw [he,hf]; decide +kernel)

theorem outcome (hn : ¬C.IndependentList S) : K.DuoOutcome S := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with hf|he
    · exact D.vacant_outcome h hi K hg hn hf
    exact D.swap.vacant_outcome h hi K hg hn he
  have hg' := nonempty_iff_ne_empty.mpr hg
  by_cases hrs : r = s
  case pos =>
    subst s
    by_cases hE : ∃ k, C.ExteriorOption g k
    · obtain ⟨k,H⟩ := hE
      by_cases he : ∃ a, C.BaseKey e a
      · obtain ⟨a,A⟩ := he
        exact D.shared_tickets h hi K H A
      by_cases hf : ∃ a, C.BaseKey f a
      · obtain ⟨a,A⟩ := hf
        exact D.swap.shared_tickets h hi K H A
      exact .pattern (D.outer_pattern h H (D.unchanged h H he) (D.swap.unchanged h H hf))
    exact D.duo_marks h hi K hg' (fun t ht => hE ⟨_,ht⟩) hn
  rcases D.different_cases h hrs hg' with H|H
  · exact D.different_pays h hi K H hn
  exact D.swap.different_pays h hi K H hn

end ShortDuo
end
end Tuza.ColorPlan

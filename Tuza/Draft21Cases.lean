import Tuza.Draft21Lists

/-! All two-singleton cases of Section 21. The exceptional
patterns P and D′ return to their respective payment rules. -/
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

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
include D h hi

theorem draft_vacant (hg : C.fullTriangles g = ∅)
    (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card) :
    K.DraftOutcome S := by
  obtain ⟨q,H,B,_⟩ := D.empty_quote h hi K hg ho
  cases H with
  | zero he hf =>
    suffices hh : ∀ p ∈ S, ∀ a, ¬C.ExteriorOption p a from
      D.draft_self h K (D.zero_options h K hg hh) (by norm_num) hh
    intro p hp
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact no_exterior_count D.single D.left he
    · exact no_exterior_count D.single D.right hf
    intro a ha
    exact notMem_empty a (empty_options h.feasible hg ▸ mem_exteriorOptions.mpr ha)
  | oneSingle he hf A =>
    exact D.draft_one_bare h B.draft_home hg A hf .relaxed (.inl rfl) (.inl (by decide +kernel))
      (by rw [he]; decide +kernel)
  | oneSpoke he hf A => exact D.draft_single_probe h K hg A he hf
  | two he hf A =>
    exact D.draft_one_bare h B.draft_home hg A hf .standard (DraftSide.two D.left D.ef (by
      apply option_two; rw [card_exteriorOptions D.single D.left,he])) (.inl (by decide +kernel))
      (by rw [he]; decide +kernel)
  | large he hf A =>
    refine D.draft_one_bare h B.draft_home hg A hf .large
      (DraftSide.two D.left D.ef (by apply option_two; rw [card_exteriorOptions D.single D.left]; omega))
      (.inr ⟨rfl,_,_,_,_,D,he⟩) ?_
    have hp : Offer.large.price = 6 := by decide +kernel
    linarith only [hp,duo_rate_cap (1 + (C.exteriorBases e).card)]
  | light he hf A J =>
    exact D.draft_light_bare h B.draft_home hg A J .relaxed (.inl rfl) (.inl rfl) (.inl (by decide +kernel))
      (by rw [he,hf]; decide +kernel)
  | conditional he hf A =>
    rcases A with A|A
    · exact D.draft_two_probes h K hg A he hf
    exact D.swap.draft_two_probes h K hg A hf he
  | three he hf A J L =>
    obtain ⟨a,H⟩ := sole_exterior D.single D.right hf
    have hh := D.different h (mem_exteriorOptions.mp (L (mem_exteriorOptions.mpr H))).2
    exact D.draft_light_bare h B.draft_home hg A J .dispensableX
      (DraftSide.option D.right D.ef.symm H hh.symm)
      (DraftSide.two D.left D.ef (by apply option_two; rw [card_exteriorOptions D.single D.left,he])) (.inl (by decide +kernel))
      (by rw [he,hf]; decide +kernel)
  | four he hf A J ho =>
    obtain ⟨α,x,y,u,v,hS,_,_,M⟩ := ho
    exact D.draft_light_bare h B.draft_home hg A J .doubled
      (DraftSide.two D.right D.ef.symm (by apply option_two; rw [card_exteriorOptions D.single D.right,hf]))
      (DraftSide.two D.left D.ef (by apply option_two; rw [card_exteriorOptions D.single D.left,he]))
      (.inr ⟨rfl,α,x,y,u,v,hS,M⟩) (by rw [he,hf]; decide +kernel)

theorem draft_outcome
    (hp : ¬C.DuoPrime S) (hm : ¬∃ T R, C.PatternP S T R) : K.DraftOutcome S := by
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
      obtain ⟨T,R,H',_⟩ := D.outer_pattern h H (D.unchanged h H he) (D.swap.unchanged h H hf)
      exact False.elim (hm ⟨T,R,H'⟩)
    exact D.draft_marks h hi K hg' (fun t ht => hE ⟨_,ht⟩)
  rcases D.different_cases h hrs hg' with H|H
  · exact D.draft_different h hi K H hp
  exact D.swap.draft_different h hi K H hp


theorem draft_cases :
    C.DuoPrime S ∨ (∃ T R, C.PatternP S T R) ∨ K.DraftOutcome S := by
  by_cases hp : C.DuoPrime S
  · exact .inl hp
  by_cases hm : ∃ T R, C.PatternP S T R
  · exact .inr (.inl hm)
  exact .inr (.inr (D.draft_outcome h hi K hp hm))

end ShortDuo

end
end Tuza.ColorPlan

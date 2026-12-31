import Tuza.Direct20WireGuard

/-! ## §21. The guarded choices for all residual short lists -/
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
variable (K : C.BlockKit) (D : C.ShortDuo S e f g r s)
include D h hi

/-- With no third list, a dispensable partner at e leaves exactly one
exterior option at f. Buy either f itself on heads, or the light
tickets of both lists, according to the number of options at e. -/
theorem alternative_vacant (hg : C.fullTriangles g = ∅)
    (hb : C.Bad21 S e r) : K.Nonstandard21 S := by
  have H := (D.empty_tail h K hg).draft_home
  have A := D.bad_partner h hb
  have hof := (D.bad_option h hi hb).resolve_right (by
    rintro ⟨t,Q,_⟩
    exact notMem_empty t (empty_options h.feasible hg ▸ mem_exteriorOptions.mpr Q))
  obtain ⟨t,Q,hn⟩ := hof
  obtain ⟨R,p,J,_,hd⟩ := hb
  have hf : (C.exteriorBases f).card = 1 := by
    refine le_antisymm ((J.common h.feasible).guard_options h hi J.outer hd D.right
      D.ef.symm (D.swap.other_empty h.feasible)) ?_
    rw [←card_exteriorOptions D.single D.right]
    exact card_pos.mpr ⟨_,mem_exteriorOptions.mpr Q⟩
  by_cases he : (C.exteriorBases e).card = 0
  · exact D.swap.alternative_one_bare h H hg A he .relaxed (.inl rfl) (.inl (by decide +kernel))
      (by rw [hf]; decide +kernel) (by decide)
  have he' : 0 < (C.exteriorOptions e).card := by
    rw [card_exteriorOptions D.single D.left]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp he'
  have B : C.OnlySingles S f := fun _ ht => (spoke_or_partner h D.single D.right ht).resolve_left
    fun hb => D.shared_guard h hi hb (mem_exteriorOptions.mp ha) (J.common h.feasible) hd
  by_cases he₁ : (C.exteriorBases e).card = 1
  · exact D.alternative_light_bare h H hg A B .relaxed (.inl rfl) (.inl rfl)
      (.inl (by decide +kernel)) (by rw [he₁,hf]; decide +kernel) (by decide)
  have he₂ := (D.both_grow h hi (by omega) hf.ge).1
  exact D.alternative_light_bare h H hg A B .dispensableX
    (DraftSide.option D.right D.ef.symm Q hn)
    (DraftSide.two D.left D.ef (by apply option_two; rw [card_exteriorOptions D.single D.left,he₂]))
    (.inl (by decide +kernel)) (by rw [he₂,hf]; decide +kernel) (by decide)

theorem alternative_different (H : C.BaseKey g r) (hp : ¬C.DuoPrime S)
    (hb : C.Bad21 S e r ∨ C.Bad21 S f s) : K.Nonstandard21 S := by
  rcases D.oriented_cases h hi K H with ⟨J,_⟩ | ⟨k,Q,hf,he,_⟩ | ⟨he,hg,hsp|pr⟩
  · have hd := D.no_same h H
    have he := (D.both_third h hi hd H J).1
    have hf := (D.swap.both_third h hi hd.symm J H).1
    exact D.alternative_changed h K H (D.two_ends h hi K H J).draft_home
      (D.third_lists h hd).2.2 (m := 1) (by rw [he,D.count_first])
      (no_exterior_full h D.single D.right hf) (by decide +kernel)
  · have hf' : C.exteriorBases f = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun T hT => notMem_empty _ (hf ▸ (mem_exteriorBases.mp hT).1)
    by_cases hk : k ∈ extended G F
    · exfalso
      rcases hb with hb|⟨R,p,J,_,hd⟩
      · refine D.good_of_unchanged h hi hf ?_ hb
        intro q hq
        have hq' := C.mem_baseKeys.mpr hq
        rwa [(D.unique_third h hi H Q).1,mem_singleton] at hq'
      have hs := D.right_required h hi H Q (J.incidence h.feasible)
        (fun hd' => (J.common h.feasible).ne (assign h hi J.left J.right hd' hd))
      exact J.outer (hs.symm ▸ hk)
    exact D.alternative_changed h K H (D.draft_exterior_tail h hi K H Q hk)
      (D.unique_third h hi H Q).2 he hf' (by decide +kernel)
  · obtain ⟨T,B⟩ := hsp
    obtain ⟨hf,hr⟩ := D.spoke_unchanged h H B
    rcases hb with hb|hb
    · exact False.elim (D.good_of_unchanged h hi hf hr hb)
    exact False.elim ((D.no_same h H) (D.swap.bad_red h hi hb B).symm)
  exact False.elim (hp ⟨_,_,_,_,_,D,H,he,hg,pr⟩)

theorem alternative (hp : ¬C.DuoPrime S)
    (hm : ¬∃ T R, C.PatternP S T R ∧ OpenTriad G F T ∧ OpenTriad G F R)
    (hb : C.Bad21 S e r) : K.Nonstandard21 S := by
  by_cases hg : C.fullTriangles g = ∅
  · exact D.alternative_vacant h hi K hg hb
  by_cases hrs : r = s
  case pos =>
    subst s
    obtain ⟨k,H,_⟩ := (D.bad_option h hi hb).resolve_left (by
      obtain ⟨R,p,J,_,hd⟩ := hb
      have hh := (J.common h.feasible).guard_shared h hi J.outer hd D.right D.ef.symm
        D.second.basic (D.swap.other_empty h.feasible)
      rintro ⟨t,Q,_⟩
      exact no_exterior_count D.single D.right (card_eq_zero.mpr hh) _ Q)
    by_cases he : ∃ a, C.BaseKey e a
    · obtain ⟨a,A⟩ := he
      exact D.alternative_shared h hi K H A
    by_cases hf : ∃ a, C.BaseKey f a
    · obtain ⟨a,A⟩ := hf
      exact D.swap.alternative_shared h hi K H A
    obtain ⟨T,R,H'⟩ := D.outer_pattern h H (D.unchanged h H he) (D.swap.unchanged h H hf)
    exact False.elim (hm ⟨T,R,H'⟩)
  rcases D.different_cases h hrs (nonempty_iff_ne_empty.mpr hg) with H|H
  · exact D.alternative_different h hi K H hp (.inl hb)
  exact D.swap.alternative_different h hi K H hp (.inr hb)

/-- Choose the quote before drawing the bits. Every standard-price
request is protected against dispensability at any other single. -/
theorem guarded_row (hp : ¬C.DuoPrime S)
    (hm : ¬∃ T R, C.PatternP S T R ∧ OpenTriad G F T ∧ OpenTriad G F R) :
    ∃ A : DraftRow K S, A.Guarded := by
  by_cases hb : C.Bad21 S e r ∨ C.Bad21 S f s
  · have H : K.Nonstandard21 S := hb.elim (D.alternative h hi K hp hm)
      (D.swap.alternative h hi K hp hm)
    obtain ⟨A,hn⟩ := H
    exact ⟨A,fun _ _ hs => False.elim (hn hs)⟩
  obtain ⟨A⟩ := (D.residual_outcome h hi K hp hm).row
  exact ⟨A,D.guarded_of_no_bad h hb⟩

end ShortDuo

end
end Tuza.ColorPlan

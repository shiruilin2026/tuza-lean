import Tuza.UnsharedLimits

/-! # The common opposite page selected by the short addition (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

open Adjacent

/-- The input is αγ and the forced page is αβδ. The γ vertex is
irrelevant to subsequent counts. -/
structure InputPage (C : ColorPlan G F) (i : PageGroup (Sym2 V)) (d : Sym2 V)
    (α β δ : V) : Prop where
  layout : ∃ γ, d = s(α, γ) ∧ C.Pages α β γ δ
  away : SeparatePage i α β δ

def TightLong (C : ColorPlan G F) (f r d : Sym2 V) :=
  (∃ t, C.ExteriorOption f t) ∨ ∃ g k b, C.SameShort f g k r b d

namespace Giant
variable (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l)
    (hl : l ∉ extended G F)
include h A U

theorem input_page_of_spoke (hs : C.OrdinarySpoke d) :
    ∃ α β δ, C.InputPage i d α β δ := by
  obtain ⟨j, hj, hd, hn⟩ := hs
  have hne : i ≠ j := fun he => A.target_ne h U.edge U.other U.call U.red U.triangle
    (he.symm ▸ hd)
  have hdis := h.feasible.disjoint (mem_sdiff.mp (mem_filter.mp A.book).1).1
    (mem_sdiff.mp (mem_filter.mp hj).1).1 hne
  have mk {α β γ δ} (he : d = s(α, γ)) (H : C.Corners j α β γ δ) :
      C.InputPage i d α β δ := by
    have hc := H.distinct
    refine ⟨⟨γ, he, ⟨by rw [pairBook, ← H.shape]; exact hj⟩⟩, ?_, disjoint_right.mp hdis H.base,
      disjoint_right.mp hdis H.first_far, disjoint_right.mp hdis H.second_far⟩
    simp at hc
    grind only
  induction d using Sym2.ind with | h x y =>
  rcases corners_at_spoke h.feasible hj hd hn with ⟨b, t, H⟩|⟨b, t, H⟩
  · exact ⟨_, _, _, mk rfl H⟩
  exact ⟨_, _, _, mk eq_swap H⟩

include hl

theorem input_page (H : C.CanUse S f r l T) :
    ∃ α β δ, C.InputPage i d α β δ := by
  obtain ⟨_, _, _, _, W, ht, _, htl, L, hs⟩ := H
  obtain ⟨_, _, j, hj, hd, _⟩ := W.base_opposite h ht L hs U.edge U.other U.call hl U.triangle htl
  exact A.input_page_of_spoke h U (OrdinarySpoke.of_occupied h.feasible
    (support_subset_occupied hj hd) (C.calls_free h.feasible U.call))

theorem via_page (P : C.InputPage i d α β δ) (H : C.CanUse S f r l T) :
    ∃ c ∈ C.conflictSet a, C.ViaPage S f r T c α β δ := by
  obtain ⟨g, t, u, R, W, ht, htr, htl, L, hs⟩ := H
  obtain ⟨c, hc, hca⟩ := W.short_conflict h ht L A.second (A.distinct h.feasible).1.symm
    A.ordinary A.outer A.triangle htr
  obtain ⟨w, hw, ho⟩ := W.base_opposite h ht L hs U.edge U.other U.call hl U.triangle htl
  have hcw : c ≠ w := by
    rintro rfl
    obtain ⟨j, hj, hd, hwj, _⟩ := ho
    have hm := conflict_support h.feasible A.book A.spoke hca
    obtain rfl := (h.feasible.mono sdiff_subset).owner (mem_filter.mp A.book).1 hj hm hwj
    exact A.target_ne h U.edge U.other U.call U.red U.triangle hd
  have hv : C.ViaSpokes S f r T c w :=
    ⟨_, _, _, _, W, ht, htr, L, hc, hw, hcw, disjoint_left.mp hs (mem_erase.mp hw).2⟩
  obtain ⟨_, rfl, Q⟩ := P.layout
  refine ⟨_, hca, ?_⟩
  rcases Q.opposite h.feasible ho (L.spoke hw).off_ordinary_core with rfl|rfl
  · exact .inl hv
  exact .inr hv

include hinj in
theorem page_tight (P : C.InputPage i d α β δ) (H : C.TightLong f r d)
    (hu : u ∈ r) (ha : u ∈ a) :
    (s(α, δ) ∈ supplement G F ∨ s(β, δ) ∈ supplement G F) ∨
    (u = α ∨ u = β ∨ u = δ) := by
  obtain ⟨γ, rfl, Q⟩ := P.layout
  rcases H with ⟨t, ht⟩|⟨g, k, b, B⟩
  · obtain ⟨d', hd', hap, hs⟩ := A.long_supplement h hinj U hl ht Q.mem
      (by simp [pairBook, book_sides])
    have hγ := hap γ (by simp)
    have hα := hap α (by simp)
    rw [pairBook, support_pair, mem_union] at hd'
    simp only [book_sides, mem_insert, mem_singleton] at hd'
    left
    rcases hd' with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp only [Sym2.mem_iff] at hα hγ <;> grind only
  have hb := (B.opposite.flip.at_book h.feasible Q.mem
    (by simp [pairBook, book_sides])).2 (tri α β δ) (by simp [pairBook])
  have hna : s(α, γ) ∉ tri α β δ := by
    have hnd := Q.distinct h.feasible
    simp only [book_sides, mem_insert, mem_singleton, Sym2.eq_iff]
    grind only
  have hbu : u ∈ b := by
    obtain ⟨v, z, y, hv, _, _, hr, _, hb, _⟩ := B.ends
    have huf : u ∉ f := fun hh => C.tip_outside h.feasible A.single A.second A.triangle A.tag
      ha hu ⟨_, by simpa using A.first, hh⟩
    rw [hr, Sym2.mem_iff] at hu
    rw [hb, Sym2.mem_iff]
    grind only
  exact .inr (endpoint_of_tri (hb.resolve_right hna) hbu)

end Giant
end Tuza.ColorPlan

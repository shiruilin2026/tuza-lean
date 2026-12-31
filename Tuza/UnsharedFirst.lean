import Tuza.UnsharedWindow

/-! # Regular neighbors when the short red meets the long edge (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

theorem SeparatePage.nonrepeat (P : SeparatePage i α β δ)
    (hf : IsFeasible (triangles G) F) (hi : i ∈ books (F \ C.B))
    (hp : s(v, w) ∈ support i) (hu : s(v, u) ∈ support i) (hvu : v ≠ u)
    (hwu : w ≠ u) (hin : u = α ∨ u = β ∨ u = δ) :
    Limited 1 fun T => C.ViaPage S f r T s(v, w) α β δ := by
  by_contra hn
  obtain ⟨_, _, A, B, hne⟩ := Limited.duplicate hn
  obtain ⟨_, _, L, R⟩ := A.repeated hf B hne
  have hδ := P.repeat_tip hp hf A B hne
  have hδw : δ = w := (Sym2.mem_iff.mp hδ).resolve_left fun he =>
    hvu (P.unique hu (by simp : v ∈ _) (by simp) (.inr (.inr he.symm)) hin)
  subst w
  have hno {T} (H : C.ViaSpokes S f r T s(v, δ) s(u, δ)) : False := by
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    have he := hf.owner (mem_sdiff.mp hi).1 H.single hu (by simpa using H.forces)
    rw [he, card_singleton] at hc
    contradiction
  rcases hin with rfl|rfl|rfl
  · exact hno L
  · exact hno R
  exact hwu rfl

namespace Giant
variable (A : C.Giant (tri x y z) s(y, z) s(x, z) m s(x, u) s(z, u) i)
    (U : C.SideBase (tri x y z) s(y, z) p q d l) (hl : l ∉ extended G F)
    (Q : C.InputPage i d α β δ)
include A h hinj U hl Q

theorem first_single (P : C.Corners i x v u w) :
    Limited 2 (C.CanUse (tri x y z) s(y, z) s(z, u) l) ∧
    (C.TightLong s(y, z) s(z, u) d → Limited 1 (C.CanUse (tri x y z) s(y, z) s(z, u) l))
    := by
  have via (T) (H : C.CanUse (tri x y z) s(y, z) s(z, u) l T) :
      C.ViaPage (tri x y z) s(y, z) s(z, u) T s(v, w) α β δ := by
    obtain ⟨_, hconf, hvia⟩ := A.via_page h U hl Q H
    rcases P.options h.feasible hconf with rfl|rfl|rfl
    · exact (A.page_not_x h hvia).elim
    · exact (A.page_not_x h hvia).elim
    exact hvia
  refine ⟨(ViaPage.limit h.feasible).sub via, ?_⟩
  intro H
  rcases A.page_tight h hinj U hl Q H (by simp : u ∈ _) (by simp) with H|H
  · exact (ViaPage.one_if_supplement h.feasible H).sub via
  have hn := P.distinct
  simp at hn
  exact (Q.away.nonrepeat h.feasible A.book P.second_far P.extended_second
    (by grind only) (by grind only) H).sub via

theorem first_double (P : C.Corners i u v x w) :
    Limited 2 (C.CanUse (tri x y z) s(y, z) s(z, u) l) ∧
    (C.TightLong s(y, z) s(z, u) d → Limited 1 (C.CanUse (tri x y z) s(y, z) s(z, u) l))
    := by
  have hn := P.distinct
  simp at hn
  have hw : OnGroup i w := P.on_iff.mpr (by simp)
  have hwy : w ≠ y := by
    rintro rfl
    have he := (A.book_meets h hw ⟨_, by simpa using A.first, by simp⟩).2
    rw [Sym2.mem_iff] at he
    grind only
  have hwz : w ≠ z := by
    rintro rfl
    have he := (A.book_meets h hw ⟨_, by simpa using A.second, by simp⟩).2
    rw [Sym2.mem_iff] at he
    grind only
  have via (T) (H : C.CanUse (tri x y z) s(y, z) s(z, u) l T) :
      C.ViaPage (tri x y z) s(y, z) s(z, u) T s(w, u) α β δ ∨
      C.ViaPage (tri x y z) s(y, z) s(z, u) T s(v, w) α β δ := by
    obtain ⟨_, hconf, hvia⟩ := A.via_page h U hl Q H
    rw [eq_swap (a := x) (b := u)] at hconf
    rcases P.options h.feasible hconf with rfl|rfl|rfl
    · rw [eq_swap (a := u) (b := x)] at hvia
      exact (A.page_not_x h hvia).elim
    · rw [eq_swap (a := u) (b := w)] at hvia
      exact .inl hvia
    exact .inr hvia
  by_cases hu : u = α ∨ u = β ∨ u = δ
  · have cap : Limited 1 (C.CanUse (tri x y z) s(y, z) s(z, u) l) := by
      refine (A.first_tip_unique h (α := α) (β := β) (δ := δ) hwy hwz).sub ?_
      intro T H
      exact (via T H).resolve_right
        (Q.away.forbid hu P.base P.first_far (by grind only) (by grind only))
    exact ⟨cap.weaken (by decide), fun _ => cap⟩
  have only (T) (H : C.CanUse (tri x y z) s(y, z) s(z, u) l T) :
      C.ViaPage (tri x y z) s(y, z) s(z, u) T s(v, w) α β δ :=
    (via T H).resolve_left fun K => hu (A.tip_in_page h (by simp : u ∈ _) (by simp) K)
  refine ⟨(ViaPage.limit h.feasible).sub only, ?_⟩
  intro H
  have hs := (A.page_tight h hinj U hl Q H (by simp : u ∈ _) (by simp)).resolve_right hu
  exact (ViaPage.one_if_supplement h.feasible hs).sub only

theorem first_count :
    Limited 2 (C.CanUse (tri x y z) s(y, z) s(z, u) l) ∧
    (C.TightLong s(y, z) s(z, u) d → Limited 1 (C.CanUse (tri x y z) s(y, z) s(z, u) l)) := by
  rcases corners_at_spoke h.feasible A.book A.spoke A.off with ⟨_, _, P⟩|⟨_, _, P⟩
  · exact A.first_single h hinj U hl Q P
  exact A.first_double h hinj U hl Q P

end Giant
end Tuza.ColorPlan

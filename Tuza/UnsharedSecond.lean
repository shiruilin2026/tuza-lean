import Tuza.UnsharedFirst

/-! # The three-neighbor bound when the short red misses the long edge (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

namespace Giant
variable (A : C.Giant (tri x y z) s(y, z) s(x, z) m s(z, u) s(x, u) i)
    (U : C.SideBase (tri x y z) s(y, z) p q d l) (hl : l ∉ extended G F)
    (Q : C.InputPage i d α β δ)
include A h

theorem book_off_y (hw : OnGroup i w) : w ≠ y := by
  rintro rfl
  have he := (A.book_meets h hw ⟨_, by simpa using A.first, by simp⟩).1
  have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  rw [Sym2.mem_iff] at he
  grind only

include U hl Q

theorem second_first (P : C.Corners i z v u w) :
    Limited 3 (C.CanUse (tri x y z) s(y, z) s(x, u) l) := by
  have hn := P.distinct
  simp at hn
  have via (T) (H : C.CanUse (tri x y z) s(y, z) s(x, u) l T) :
      C.ViaPage (tri x y z) s(y, z) s(x, u) T s(z, u) α β δ ∨
      C.ViaPage (tri x y z) s(y, z) s(x, u) T s(z, w) α β δ ∨
      C.ViaPage (tri x y z) s(y, z) s(x, u) T s(v, w) α β δ := by
    obtain ⟨_, hconf, hvia⟩ := A.via_page h U hl Q H
    rcases P.options h.feasible hconf with rfl|rfl|rfl
    · exact .inl hvia
    · exact .inr (.inl hvia)
    exact .inr (.inr hvia)
  by_cases hu : u = α ∨ u = β ∨ u = δ
  · by_cases hw : w = α ∨ w = β ∨ w = δ
    · have K := Q.away
      have first := K.nonrepeat (S := tri x y z) (f := s(y, z)) (r := s(x, u))
        h.feasible A.book A.spoke P.first_far (by grind only) (by grind only) hw
      have second := K.nonrepeat (S := tri x y z) (f := s(y, z)) (r := s(x, u))
        h.feasible A.book P.first_far A.spoke (by grind only) (by grind only) hu
      have third := K.nonrepeat (S := tri x y z) (f := s(y, z)) (r := s(x, u))
        h.feasible A.book P.second_far P.extended_second (by grind only) (by grind only) hu
      exact (first.two (second.two third)).sub via
    have hno {a T} (ha : s(a, u) ∈ support i) (hne : a ≠ u)
        (H : C.ViaPage (tri x y z) s(y, z) s(x, u) T s(a, w) α β δ) : False := by
      obtain ⟨c, hc, hh⟩ := H.intersects
      obtain rfl := (Sym2.mem_iff.mp hc).resolve_right (fun he => hw (he ▸ hh))
      exact hne (Q.away.unique ha (by simp : c ∈ _) (by simp) hh hu)
    refine ((ViaPage.limit (C := C) (S := tri x y z) (f := s(y, z)) (r := s(x, u))
      (p := s(z, u)) (α := α) (β := β) (δ := δ)
      h.feasible).weaken (show 2 ≤ 3 by decide)).sub ?_
    intro T H
    exact (via T H).resolve_right fun K =>
      K.elim (hno A.spoke (by grind only)) (hno P.extended_second (by grind only))
  refine (Q.away.pair_three (C := C) (S := tri x y z) (r := s(x, u)) (y := y)
    h.feasible P.first_far P.second_far P.base
    (by grind only) (A.book_off_y h
      (P.on_iff.mpr (by simp : v = z ∨ v = v ∨ v = u ∨ v = w)))).sub ?_
  intro T H
  exact (via T H).resolve_left fun K => hu (A.tip_in_page h (by simp : u ∈ _) (by simp) K)

theorem second_double (P : C.Corners i u v z w) :
    Limited 3 (C.CanUse (tri x y z) s(y, z) s(x, u) l) := by
  have hn := P.distinct
  simp at hn
  have via (T) (H : C.CanUse (tri x y z) s(y, z) s(x, u) l T) :
      C.ViaPage (tri x y z) s(y, z) s(x, u) T s(z, u) α β δ ∨
      C.ViaPage (tri x y z) s(y, z) s(x, u) T s(w, u) α β δ ∨
      C.ViaPage (tri x y z) s(y, z) s(x, u) T s(v, w) α β δ := by
    obtain ⟨_, hconf, hvia⟩ := A.via_page h U hl Q H
    rw [eq_swap (a := z) (b := u)] at hconf
    rcases P.options h.feasible hconf with rfl|rfl|rfl
    · rw [eq_swap (a := u) (b := z)] at hvia
      exact .inl hvia
    · rw [eq_swap (a := u) (b := w)] at hvia
      exact .inr (.inl hvia)
    exact .inr (.inr hvia)
  by_cases hu : u = α ∨ u = β ∨ u = δ
  · have hwu : s(w, u) ∈ support i := by rw [eq_swap]; exact P.first_far
    have hw := A.book_off_y h (P.on_iff.mpr (by simp : w = u ∨ w = v ∨ w = z ∨ w = w))
    have cap : Limited 3 fun T =>
        C.ViaPage (tri x y z) s(y, z) s(x, u) T s(z, u) α β δ ∨
        C.ViaPage (tri x y z) s(y, z) s(x, u) T s(w, u) α β δ := by
      by_cases hδ : δ = u
      · subst u
        exact Q.away.grid h.feasible A.spoke hw
      have hno {t} (ht : s(t, u) ∈ support i) : δ ∉ s(t, u) := by
        intro hδt
        exact hδ (Q.away.unique ht hδt (by simp) (.inr (.inr rfl)) hu)
      exact ((Q.away.one_off_tip h.feasible A.spoke (hno A.spoke)).two
        (Q.away.one_off_tip h.feasible hwu (hno hwu))).weaken (by decide)
    refine cap.sub ?_
    intro T H
    exact (via T H).imp_right fun K => K.resolve_right
      (Q.away.forbid hu P.base P.first_far (by grind only) (by grind only))
  refine ((ViaPage.limit (C := C) (S := tri x y z) (f := s(y, z)) (r := s(x, u))
      (p := s(v, w)) (α := α) (β := β) (δ := δ)
    h.feasible).weaken (show 2 ≤ 3 by decide)).sub ?_
  intro T H
  rcases via T H with K|K|K
  · exact (hu (A.tip_in_page h (by simp : u ∈ _) (by simp) K)).elim
  · exact (hu (A.tip_in_page h (by simp : u ∈ _) (by simp) K)).elim
  exact K

theorem second_count :
    Limited 3 (C.CanUse (tri x y z) s(y, z) s(x, u) l) := by
  rcases corners_at_spoke h.feasible A.book A.spoke A.off with ⟨_, _, P⟩|⟨_, _, P⟩
  · exact A.second_first h U hl Q P
  exact A.second_double h U hl Q P

end Giant
end Tuza.ColorPlan

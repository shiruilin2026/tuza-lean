import Tuza.MixedBook
import Tuza.MixedUnique

/-! # A nonexceptional adjacency with an option side and a giant side (§9.2(2)) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (A : C.OptionSide (tri u v x) s(u, v) e)
    (B : C.Giant (tri u w y) s(u, w) k n b s j)
    (hn : [u, v, w, x, y].Nodup) (hst : s ≠ s(v, w))
include J h hinj A B hn hst

theorem mixed_inner (E : C.SideBase (tri u v x) s(u, v) e a d s) : False := by
  obtain ⟨z, hz, rfl, rfl, rfl, rfl, rfl⟩ := J.mixed_align h hn E (B.side h.feasible)
    (A.empty.quiet h) B.outer hst
  obtain ⟨a', d', r, R, hr, hrs⟩ := A.away s(u, z)
  have hrt : r ≠ s(v, w) := by
    rintro rfl
    have he := (R.join_red hn).1
    rw [Sym2.eq_iff] at he
    simp at hn
    grind only
  have hd := J.base_target h R B hrt hst hrs
  obtain ⟨p, q, l, r', Z⟩ := B.side_exists h.feasible
  rcases J.mixed_red h hinj B R hr hrt hd Z with heq|heq
  · subst r'
    have he := (B.side_on Z hst.symm).symm.trans (Z.reversed_join hn).1
    rw [Sym2.eq_iff] at he
    simp at hn
    grind only
  subst r'
  obtain ⟨c, hc, rfl, _, rfl, rfl, rfl⟩ := J.mixed_opposite h B hn R Z hr hrt
  exact J.mixed_book h B E R Z hr hd hn hz hc

/-- The option on the outer demand uses the joining red. The only
base contact off the opposite priority edge is the triangle through v. -/
theorem mixed :
    ¬ Three (C.ExteriorOption e) ∧ e = s(v, x) ∧ C.ExteriorOption e s(v, w) ∧
    k = s(w, y) ∧ ∃ X ∈ C.baseTriangles k, X = tri w y v ∧
      ∀ p ∈ tri u w y, p ≠ s(u, w) → ∀ Y ∈ C.baseTriangles p, p = k ∧ Y = X := by
  refine ⟨J.mixed_two h hinj A B hst, ?_⟩
  obtain ⟨_, _, r, E, hr, heq|heq⟩ := J.mixed_collision h hinj A B hst
  · subst r
    obtain ⟨rfl, _⟩ := E.join_red hn
    obtain ⟨_, _, r₂, R, hR, hrt⟩ := A.away s(v, w)
    have hrs : r₂ ≠ s := fun heq => J.mixed_inner h hinj A B hn hst (heq ▸ R)
    exact ⟨rfl, E.exterior hr, J.mixed_unique h hinj B hn hst R hR hrt hrs⟩
  subst r
  exact (J.mixed_inner h hinj A B hn hst E).elim

end PriorityJoin
end Tuza.ColorPlan

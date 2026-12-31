import Tuza.MixedAdjacency
import Tuza.PriorityAdjacency

/-! # Exceptional adjacencies issued by a giant with an exterior base contact (§9.2(3)) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

theorem SideContact.join_location
    (D : C.SideContact (tri u v x) s(u, v) e a s(v, w))
    (hn : [u, v, w, x, y].Nodup) : e = s(v, x) ∧ a = s(x, w) := by
  have he := D.side
  obtain ⟨α, β, γ, rfl, rfl, hr, _⟩ := named_contact D.triangle rfl
  clear D
  simp only [OffPriority, Sym2.eq_iff, List.mem_cons, List.not_mem_nil, List.nodup_cons,
    List.nodup_nil] at *
  grind only

theorem side_of_not_marked (ha : ¬ C.MarkedAdditions S f) :
    ∃ p q d r, C.SideBase S f p q d r ∧ r ∉ extended G F := by
  by_contra! hnone
  exact ha fun _ _ _ _ U => U.red.resolve_left fun ho => ho (hnone _ _ _ _ U)

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (A : C.Giant (tri u v x) s(u, v) e m a s(v, w) i)
    (hn : [u, v, w, x, y].Nodup)
    (U : C.SideBase (tri u v x) s(u, v) p q d r) (hr : r ∉ extended G F)

include h A hn U in
theorem issued_location : p = s(v, x) ∧ r ≠ s(v, w) := by
  obtain ⟨he, ha⟩ := (A.side h.feasible).join_location hn
  have hrt : r ≠ s(v, w) := by
    rintro rfl
    exact U.no_spoke A.ordinary ((U.join_red hn).2.trans ha.symm)
  exact ⟨(A.side_on U hrt).trans he, hrt⟩

include J h hn in
theorem outer_avoids (U : C.SideBase (tri u v x) s(u, v) s(v, x) q d r)
    (hr : r ∉ extended G F) (hrt : r ≠ s(v, w))
    (Q : QuietSides F G (tri u w y) s(u, w)) (hk : k ∈ tri u w y) :
    Apart k q ∧ Apart k r := by
  obtain ⟨α, β, γ, he, hq, hred, _⟩ := named_contact U.triangle rfl
  have ho := U.contact.outer_tip h J Q hr hrt hn he hq hred
  rw [Sym2.eq_iff] at he
  subst q r
  constructor <;> intro z hzk hz
  all_goals
    have hz' := endpoint_of_tri hk hzk
    rw [Sym2.mem_iff] at hz
    simp at hn ho
    grind only

include J h hinj A hn U hr

/-- At an option endpoint the joining red is forced, and two
distinct options are all that can occur on the demand. -/
theorem issued_bc (B : C.OptionSide (tri u w y) s(u, w) k) :
    ¬ Three (C.ExteriorOption k) ∧ k = s(w, y) ∧ C.ExteriorOption k s(v, w) := by
  obtain ⟨rfl, hrt⟩ := issued_location h A hn U
  refine ⟨J.flip.no_three_options h hinj B U hr hrt, ?_⟩
  obtain ⟨b₁, _, s, Z, hs, heq⟩ := J.flip.option_collision h hinj B U hr hrt
  obtain ⟨ha, hb⟩ := J.outer_avoids h hn U hr hrt (B.empty.quiet h) B.edge
  rcases heq with heq|heq|heq
  · subst s
    exact ⟨(Z.reversed_join hn).1, Z.exterior hs⟩
  · subst s
    obtain ⟨_, hk, hz⟩ := common_vertex_in_triangle Z.triangle (by simp : k ∈ _) (by simp : r ∈ _)
    exact (hb _ hk hz).elim
  subst q
  obtain ⟨_, hk, hz⟩ := common_vertex_in_triangle Z.triangle (by simp : k ∈ _) (by simp : b₁ ∈ _)
  exact (ha _ hk hz).elim

/-- The retained input lies in the spoke book, and every opposite
base contact must use the joining red. The uniqueness argument only
requires membership in this book, regardless of the page. -/
theorem issued_giant (B : C.Giant (tri u w y) s(u, w) k n b s j) (hst : s ≠ s(v, w)) :
    k = s(w, y) ∧ ∃ X ∈ C.baseTriangles k, X = tri w y v ∧
      ∀ p ∈ tri u w y, p ≠ s(u, w) → ∀ Y ∈ C.baseTriangles p, p = k ∧ Y = X := by
  obtain ⟨rfl, hrt⟩ := issued_location h A hn U
  have hrs : r ≠ s := by
    rintro rfl
    obtain ⟨_, ha⟩ := J.outer_avoids h hn U hr hrt (B.quiet h) B.second
    obtain ⟨_, hk, hz⟩ := common_vertex_in_triangle B.triangle
      (by simp : k ∈ _) (by simp : r ∈ _)
    exact ha _ hk hz
  exact J.mixed_unique h hinj B hn hst U hr hrt hrs

end PriorityJoin
end Tuza.ColorPlan

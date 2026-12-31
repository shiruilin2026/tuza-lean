import Tuza.IssuedAdjacency
import Tuza.OptionConclusion

/-! # Mixed and exceptional adjacencies in terms of actual contact lists (§9.2) -/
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
include J h hinj hn

include A B hst in
/-- In addition to the list lengths, the second option misses the
entire short-spoke book, hence in particular the tip of its contact. -/
theorem merged_mixed :
    (C.exteriorBases e).card = 2 ∧ e = s(v, x) ∧ tri v x w ∈ C.exteriorBases e ∧
    k = s(w, y) ∧ tri w y v ∈ C.baseTriangles k ∧
    (∀ p ∈ tri u w y, p ≠ s(u, w) → ∀ Y ∈ C.baseTriangles p, p = k ∧ Y = tri w y v) ∧
    (∀ Y ∈ C.exteriorBases e, Y ≠ tri v x w → ∀ a ∈ Y, ∀ z ∈ a, ¬ OnGroup j z) := by
  obtain ⟨h₃, he, ho, hk, _, hX, rfl, hu⟩ := J.mixed h hinj A B hn hst
  refine ⟨A.card_two J.left h₃, he, A.at_join hn ho, hk, hX, hu, ?_⟩
  intro Y hY hne a ha z hz
  obtain ⟨hY, t, ht, ht'⟩ := mem_exteriorBases.mp hY
  obtain ⟨q, d, r, U, rfl⟩ := SideBase.of_member A.edge A.other hY
  have hrt : r ≠ s(v, w) := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := U.join_red hn
    exact hne (tri_edges _ _ _).symm
  have hr : r ∉ extended G F := by
    rw [mem_insert, mem_insert, mem_singleton] at ht
    have h₁ := mem_union_left (supplement G F) (IsFeasible.single_sub J.left A.edge)
    have h₂ := mem_union_left (supplement G F)
      (in_old_support (core_subset _ U.call.base_core))
    obtain rfl := (ht.resolve_left (ne_of_mem_of_not_mem h₁ ht').symm).resolve_left
      (ne_of_mem_of_not_mem h₂ ht').symm
    exact ht'
  have hrs : r ≠ s := fun heq => J.mixed_inner h hinj A B hn hst (heq ▸ U)
  have hd := J.base_target h U B hrt hst hrs
  refine U.call.ordinary_target h J.left U.edge U.red U.triangle B.book hd ?_
  simp only [mem_insert, mem_singleton] at ha
  grind only

variable (D : C.Giant (tri u v x) s(u, v) e m a s(v, w) i)
    (hd : ¬ C.MarkedAdditions (tri u v x) s(u, v))
include D hd

theorem merged_issued_bc (Z : C.OptionSide (tri u w y) s(u, w) k) :
    (C.exteriorBases k).card = 2 ∧ k = s(w, y) ∧ tri w y v ∈ C.exteriorBases k := by
  obtain ⟨_, _, _, _, U, hr⟩ := side_of_not_marked hd
  obtain ⟨h₃, hk, ho⟩ := J.issued_bc h hinj D hn U hr Z
  have hn' : [u, w, v, y, x].Nodup := by simp at hn ⊢; grind only
  exact ⟨Z.card_two J.right h₃, hk, Z.at_join hn' (by rw [Sym2.eq_swap]; exact ho)⟩

include B hst in
theorem merged_issued_giant :
    k = s(w, y) ∧ tri w y v ∈ C.baseTriangles k ∧
    ∀ p ∈ tri u w y, p ≠ s(u, w) → ∀ Y ∈ C.baseTriangles p, p = k ∧ Y = tri w y v := by
  obtain ⟨_, _, _, _, U, hr⟩ := side_of_not_marked hd
  obtain ⟨hk, _, hX, rfl, hu⟩ := J.issued_giant h hinj D hn U hr B hst
  exact ⟨hk, hX, hu⟩

end PriorityJoin
end Tuza.ColorPlan

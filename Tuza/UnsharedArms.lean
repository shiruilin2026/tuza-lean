import Tuza.UnsharedBase

/-! # Equal and unequal short reds opposite a single exterior addition (§15.1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

theorem ShortSpoke.different_input (B : C.ShortSpoke T g s(u, y) b r j)
    (h : IsFeasible (triangles G) F)
    (U : C.SideBase S f s(u, x) q d l) (hl : l ∉ extended G F) (hlr : l ≠ r) :
    y ∉ d := by
  intro hy
  have hu : u ∉ q := fun hu => (U.call.leg h hu hy).1.off_single B.single B.second
  obtain ⟨α, β, c, he, hq, hred, _⟩ := named_contact U.triangle rfl
  have hl' : l = s(u, c) ∧ c ∈ q := by
    subst q l
    rw [Sym2.eq_iff] at he
    simp only [Sym2.mem_iff] at hu ⊢
    grind only
  have H := (U.call.leg h hl'.2 hy).1.rev
  have huy : G.Adj u y := triangle_subset_edges G
    ((h.valid _ B.single).subset (mem_singleton_self _)) B.second
  have huc : G.Adj u c := triangle_subset_edges G U.triangle (by rw [← hl'.1]; simp : s(u, c) ∈ _)
  apply hlr
  refine B.unique _ ⟨hl, _, H.nonbase, ?_⟩
  rw [hl'.1, ← tri_edges]
  exact triangle_mem G huy (H.adj h) huc.symm

/-- Equal red meeting both long demands at their common endpoint.
The vertex on the other short demand is outside the input. -/
structure SameShort (C : ColorPlan G F) (f g k r b d : Sym2 V) : Prop where
  ends : ∃ u z y, u ∈ f ∧ u ∈ g ∧ z ∉ f ∧ r = s(u, z) ∧
    k = s(u, y) ∧ b = s(y, z) ∧ y ∉ d
  opposite : C.Opposed d b
  noLong : ∀ t, ¬ C.ExteriorOption f t

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (B : C.ShortSpoke T g k b s j)
    (hrt : r ≠ t) (hlt : l ≠ t) (hst : s ≠ t)
include J h

theorem short_target (U : C.SideBase S f p q d l) (B : C.ShortSpoke T g k b s j)
    (hlt : l ≠ t) (hst : s ≠ t) (hls : l ≠ s) :
    d = b ∨ C.Opposed d b := by
  have W := J.requests h U.contact B.side_contact B.outer hlt hst hls (U.no_spoke B.ordinary)
  exact or_iff_not_imp_left.mpr fun hn =>
    W.base_spoke h U.call B.ordinary (U.separate h J.left) hn

include A U hrt hlt

include B hst in
theorem unshared_different (hrs : r ≠ s) : l = s := by
  have hij : i = j := by
    have hiF := (mem_sdiff.mp (mem_filter.mp A.book).1).1
    have hjF := (mem_sdiff.mp (mem_filter.mp B.book).1).1
    by_cases he : a = b
    · exact h.feasible.owner hiF hjF A.spoke (he.symm ▸ B.spoke)
    have W := J.requests h (A.side h.feasible) B.side_contact B.outer hrt hst hrs he
    have H := (W.spokes h A.ordinary B.ordinary).at_book h.feasible B.book B.spoke
    exact h.feasible.owner hiF hjF A.spoke H.1
  by_contra hls
  have hd := A.target_ne h U.edge U.other U.call U.red U.triangle
  rw [hij] at hd
  rcases J.short_target h U B hlt hst hls with hdb|ho
  · exact hd (hdb.symm ▸ B.spoke)
  exact hd (ho.at_book h.feasible B.book B.spoke).1

include hinj in
theorem unshared_same (hl : l ∉ extended G F) (B : C.ShortSpoke T g k b r j) :
    C.SameShort f g k r b d := by
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := J.shape h.feasible
  have X := A.side h.feasible
  have Y := B.side_contact
  have H := equal_arms hn X.side Y.side A.triangle B.triangle
    (X.out h.feasible J.right) (Y.out h.feasible J.left)
    (X.avoid_outer J.outer) (Y.avoid_outer J.outer) hrt
  obtain ⟨rfl, hlr, _⟩ := U.equal_position hn H (U.contact.out h.feasible J.right).1
    (U.no_spoke A.ordinary) (U.no_spoke B.ordinary) (A.side_on U)
  have hh := J.short_target h U B hlt hrt hlr
  have hd : d ∈ support j := by
    rcases hh with hdb|ho
    · exact hdb.symm ▸ B.spoke
    exact (ho.at_book h.feasible B.book B.spoke).1
  rcases H with ⟨z, rfl, rfl, rfl, rfl, rfl, hz⟩|⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hy := B.different_input h.feasible U hl hlr
    refine ⟨⟨u, z, y, by simp, by simp, ?_, rfl, rfl, rfl, hy⟩, ?_, ?_⟩
    · simp at hz ⊢
      grind only
    · exact hh.resolve_left (fun he => hy (by rw [he]; simp))
    · intro t ht
      exact A.long_misses h hinj U hl ht B.book hd (by simp : z ∈ s(u, z))
        ⟨_, B.spoke, by simp⟩
  exact (U.call.ordinary_target h J.left U.edge U.red U.triangle B.book hd
    (z := x) (.inl (by simp)) ⟨_, B.spoke, by simp⟩).elim

end PriorityJoin
end Tuza.ColorPlan

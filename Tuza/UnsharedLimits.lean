import Tuza.UnsharedTips

/-! # Counting choices that have to use one of two specified spokes (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

namespace SeparatePage
variable (P : SeparatePage i α β δ) (hf : IsFeasible (triangles G) F)
include P

theorem forbid (hu : u = α ∨ u = β ∨ u = δ) (hv : s(u, v) ∈ support i)
    (hw : s(u, w) ∈ support i) (huv : u ≠ v) (huw : u ≠ w)
    (H : C.ViaPage S f r T s(v, w) α β δ) : False := by
  obtain ⟨t, ht, hc⟩ := H.intersects
  rcases Sym2.mem_iff.mp ht with rfl|rfl
  · exact huv (P.unique hv (by simp : u ∈ _) (by simp) hu hc)
  exact huw (P.unique hw (by simp : u ∈ _) (by simp) hu hc)

include hf

/-- With two spokes on one page and distinct common tips, repetition
of either spoke excludes the other. -/
theorem pair_limit (hu : s(u, w) ∈ support i) (hv : s(v, w) ∈ support i)
    (hb : s(u, v) ∈ support i) (hn : u ≠ v) (hδ : δ ≠ w) :
    Limited 2 fun T =>
      C.ViaPage S f r T s(u, w) α β δ ∨ C.ViaPage S f r T s(v, w) α β δ := by
  by_cases h₁ : δ = u
  · subst u
    exact (ViaPage.limit hf).sub fun _ H => H.resolve_right
      (P.forbid (.inr (.inr rfl)) hb hu hn hδ)
  by_cases h₂ : δ = v
  · subst v
    rw [eq_swap (a := u) (b := δ)] at hb
    exact (ViaPage.limit hf).sub fun _ H => H.resolve_left
      (P.forbid (.inr (.inr rfl)) hb hv hn.symm hδ)
  exact (P.one_off_tip hf hu (by simp [h₁, hδ])).two
    (P.one_off_tip hf hv (by simp [h₂, hδ]))

theorem pair_three (hz : s(z, w) ∈ support i) (hv : s(v, w) ∈ support i)
    (hb : s(z, v) ∈ support i) (hn : z ≠ v) (hy : v ≠ y) :
    Limited 3 fun T =>
      C.ViaPage S s(y, z) r T s(z, w) α β δ ∨ C.ViaPage S s(y, z) r T s(v, w) α β δ := by
  by_cases hδ : δ = w
  · subst w
    exact P.grid hf hz hy
  exact (P.pair_limit hf hz hv hb hn hδ).weaken (by decide)

end SeparatePage

namespace Giant
variable (A : C.Giant (tri x y z) s(y, z) s(x, z) m s(x, u) s(z, u) i)
include A h

/-- If the choice tip is u, one of the two endpoints of the long edge
is forced into the neighboring single according to whether yu is a spoke. -/
theorem first_tip (H : C.ViaPage (tri x y z) s(y, z) s(z, u) T s(v, u) α β δ)
    (hvy : v ≠ y) (hvz : v ≠ z) :
    (C.OrdinarySpoke s(y, u) ∧ s(y, v) ∈ T) ∨
    (¬ C.OrdinarySpoke s(y, u) ∧ s(z, v) ∈ T) := by
  obtain ⟨_, _, _, _, l, _, W, ht, hn, L, hp, _⟩ := H.witness
  have hu := A.tip_out h (by simp : u ∈ _) (by simp) W ht hn L
  obtain ⟨hv, hs⟩ := (L.spoke_ends hp).resolve_right (fun hh => hu hh.1)
  have hT := (h.feasible.valid _ W.second).subset (mem_singleton_self _)
  obtain ⟨c, ⟨rfl, rfl⟩|⟨rfl, rfl⟩⟩ := W.split
  · have hy : y ∈ l := by
      by_contra hyl
      have hc := hs c ((L.endpoint h.feasible W.right).resolve_left hyl)
      have hcz : G.Adj c z :=
        (show G.Adj z c from triangle_subset_edges G W.triad (by simp : s(z, c) ∈ _)).symm
      have huz : G.Adj u z :=
        (show G.Adj z u from triangle_subset_edges G A.triangle (by simp : s(z, u) ∈ _)).symm
      exact hc.rev.no_loose_pair h hcz huz (by rw [eq_swap]; exact W.red)
        (by rw [eq_swap]; exact .inl A.outer)
    exact .inl ⟨(hs y hy).rev, triangle_ends hT W.right L.unused (by simp) hv hvy.symm⟩
  have hz : z ∉ l := fun hh => (hs z hh).rev.not_red h.feasible (.inl A.outer)
  have hc := hs c ((L.endpoint h.feasible W.right).resolve_left hz)
  have hyc : G.Adj y c := triangle_subset_edges G W.triad (by simp : s(y, c) ∈ _)
  exact .inr ⟨fun hy => hy.no_red_pair h hc.rev hyc W.red,
    triangle_ends hT W.right L.unused (by simp) hv hvz.symm⟩

theorem first_tip_unique (hvy : v ≠ y) (hvz : v ≠ z) :
    Limited 1 fun T => C.ViaPage (tri x y z) s(y, z) s(z, u) T s(v, u) α β δ := by
  apply Limited.one
  intro T X H H'
  have one {p : Sym2 V} (ht : p ∈ T) (hx : p ∈ X) : T = X := singleton_injective
    (h.feasible.owner H.single H'.single (by simpa using ht : p ∈ _) (by simpa using hx))
  rcases A.first_tip h H hvy hvz with H|H <;> rcases A.first_tip h H' hvy hvz with H'|H'
  · exact one H.2 H'.2
  · exact (H'.1 H.1).elim
  · exact (H.1 H'.1).elim
  exact one H.2 H'.2

end Giant
end Tuza.ColorPlan

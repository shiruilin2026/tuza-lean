import Tuza.UnsharedCount

/-! # Excluding the single vertex and the short tip from unused edges (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

namespace Giant
variable (A : C.Giant (tri x y z) s(y, z) s(x, z) m a r i)
include A h

theorem via_not_x (H : C.ViaSpokes (tri x y z) s(y, z) r T s(x, u) q) : False := by
  obtain ⟨g, t, l, R, W, ht, hn, L, hp, _⟩ := H
  have hs := (h.feasible.valid _ W.first).subset (mem_singleton_self _)
  have hnd := tri_distinct hs
  have hxo : x ∉ l := by
    intro hx
    obtain ⟨v, hv, hvg⟩ := common_vertex_in_triangle W.triad
      (by simp : s(y, z) ∈ _) (by simp : g ∈ _)
    have he : x ≠ v := by rw [Sym2.mem_iff] at hv; grind only
    have hxy := edge_of_endpoints (x := x) (y := y) (z := z)
      (show x = x ∨ x = y ∨ x = z by simp)
      (endpoint_of_tri W.left hv) he
    exact disjoint_left.mp (W.separate h.feasible) hxy (triangle_ends
      ((h.feasible.valid _ W.second).subset (mem_singleton_self _)) L.unused W.right hx hvg he)
  obtain ⟨_, hx⟩ := (L.spoke_ends hp).resolve_left fun he => hxo he.1
  have hyl : y ∉ l := fun hy => (hx y hy).off_single W.first (by simp [tri])
  have hzl : z ∉ l := fun hz => (hx z hz).off_single W.first (tip_edge _ _ _)
  obtain ⟨v, ⟨rfl, rfl⟩|⟨rfl, rfl⟩⟩ := W.split
  · have hv := hx v ((L.endpoint h.feasible W.right).resolve_left hyl)
    apply hn
    refine A.no_other_basic (tip_edge x y z) (by rw [ne_eq, Sym2.eq_iff]; grind only)
      ⟨ht, _, hv.nonbase, ?_⟩
    rw [← book_sides]
    exact triangle_mem G (triangle_subset_edges G hs (tip_edge _ _ _))
      (triangle_subset_edges G W.triad (by simp : s(z, v) ∈ _)) (hv.adj h.feasible).symm
  have hv := hx v ((L.endpoint h.feasible W.right).resolve_left hzl)
  have he : s(x, y) ∈ tri x y z := by simp [tri]
  apply hn
  refine A.no_other_basic he (by rw [ne_eq, Sym2.eq_iff]; grind only)
    ⟨ht, _, hv.nonbase, ?_⟩
  rw [← book_sides]
  exact triangle_mem G (triangle_subset_edges G hs he)
    (triangle_subset_edges G W.triad (by simp : s(y, v) ∈ _)) (hv.adj h.feasible).symm

theorem page_not_x (H : C.ViaPage (tri x y z) s(y, z) r T s(x, u) α β δ) : False := by
  obtain ⟨_, _, H⟩ := H.witness
  exact A.via_not_x h H

end Giant

namespace Giant
variable (A : C.Giant S f e m a r i)
include A h

theorem tip_out (hu : u ∈ r) (ha : u ∈ a) (W : C.CommonContact S T f g t)
    (ht : t ∉ extended G F) (hn : t ≠ r) (L : C.Regular T l R) : u ∉ l := by
  obtain ⟨x, y, z, rfl, rfl, rfl, htri⟩ := named_contact A.triangle rfl
  have hnd := tri_distinct (show tri x y z ∈ triangles G from htri ▸ A.triangle)
  obtain rfl : u = z := by rw [Sym2.mem_iff] at hu ha; grind only
  apply fun he => hn ((W.swap.guard L (k := t) (.inl ⟨ht, rfl⟩)).cross_key h L.unused
    A.second he (by simp : y ∈ s(x, y)) ?_ ?_)
  · rw [eq_swap]
    exact triangle_subset_edges G A.triangle (by simp)
  rw [eq_swap]
  exact A.tag

theorem tip_in_other (hu : u ∈ r) (ha : u ∈ a)
    (H : C.ViaSpokes S f r T s(v, u) q) : u ∈ q := by
  obtain ⟨_, _, l, R, W, ht, hn, L, hp, hq, hne, _⟩ := H
  have hu' := A.tip_out h hu ha W ht hn L
  have he : R.erase l = {s(v, u), q} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq))
      (by rw [L.count, card_pair hne])
  have hh : R = {l, s(v, u), q} := by rw [← he, insert_erase L.chosen]
  obtain ⟨x, y, z, rfl, heq, rfl, _⟩ := named_contact L.triangle hh
  simp only [Sym2.eq_iff, Sym2.mem_iff] at heq hu' ⊢
  grind only

theorem tip_in_page (hu : u ∈ r) (ha : u ∈ a)
    (H : C.ViaPage S f r T s(v, u) α β δ) : u = α ∨ u = β ∨ u = δ := by
  obtain ⟨_, he, H⟩ := H.witness
  have hh := A.tip_in_other h hu ha H
  rcases he with rfl|rfl <;> rw [Sym2.mem_iff] at hh <;> grind only

end Giant
end Tuza.ColorPlan

import Tuza.UnsharedUnique

/-! # A paired short red misses the other single in §15.1 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

def PairedShortKeys (C : ColorPlan G F) (T : Finset (Sym2 V)) (g s : Sym2 V) : Prop :=
  ∀ p ∈ T, p ≠ g → C.BasicKey p s

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.Giant S f e m a r i)
    (hrt : r ≠ t) (H : C.PairedShortKeys T g s)
include h J A hrt H

/-- A basic on the two short edges has exterior red yz. If z were
on the other single, the partner on the second short demand would
be an exterior edge or would make a forbidden basic contact. -/
theorem paired_miss (hp : p ∈ S) : Apart s p := by
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := J.shape h.feasible
  simp at hn
  have h₁ := H _ (tip_edge u w y) (by rw [ne_eq, Sym2.eq_iff]; grind only)
  have h₂ := H s(w, y) (by simp [tri]) (by rw [ne_eq, Sym2.eq_iff]; grind only)
  obtain ⟨hs, b, hb, ht⟩ := h₂
  obtain ⟨_, q, _, h₁⟩ := h₁
  obtain ⟨c, hc, hcs⟩ := common_vertex_in_triangle h₁ (by simp : s(u, y) ∈ _) (by simp : s ∈ _)
  obtain ⟨α, β, z, he, hb', hs', _⟩ := named_contact ht rfl
  have hsu : s ≠ s(u, w) := ne_of_mem_of_not_mem (mem_union_left (supplement G F)
    (IsFeasible.single_sub J.right J.second)) hs |>.symm
  have hsy : s ≠ s(u, y) := ne_of_mem_of_not_mem (mem_union_left (supplement G F)
    (IsFeasible.single_sub J.right (tip_edge _ _ _))) hs |>.symm
  have hbz : b = s(w, z) ∧ s = s(y, z) := by
    subst b s
    have hαz := (show G.Adj α z from triangle_subset_edges G ht (by simp : s(α, z) ∈ _)).ne
    simp only [Sym2.eq_iff, Sym2.mem_iff, ne_eq] at hc hcs he hsu ⊢
    grind only
  obtain ⟨rfl, rfl⟩ := hbz
  intro c' hc' hc'p
  have hcp := endpoint_of_tri hp hc'p
  have hbw : s(w, z) ≠ s(v, w) := ne_of_mem_of_not_mem
    (mem_union_left _ (in_old_support (mem_sdiff.mp hb).1)) J.outer
  have hzx : z = x := by
    simp only [Sym2.eq_iff, Sym2.mem_iff, ne_eq] at hc' hsy hbw
    grind only
  subst z
  have hS := (h.feasible.valid _ J.left).subset (mem_singleton_self _)
  have hvx : s(v, x) ∈ tri u v x := by simp [tri]
  have hvw : G.Adj v w := triangle_subset_edges G J.contact (by simp : s(v, w) ∈ _)
  have hwx : G.Adj w x := triangle_subset_edges G ht (by simp : s(w, x) ∈ _)
  have hlt : {s(v, x), s(w, x), s(v, w)} ∈ triangles G := by
    rw [Sym2.eq_swap (a := w) (b := x), ← tri_edges]
    exact triangle_mem G (triangle_subset_edges G hS hvx) hwx.symm hvw.symm
  exact hrt (A.no_other_basic hvx (by rw [ne_eq, Sym2.eq_iff]; grind only)
    ⟨J.outer, _, hb, hlt⟩).symm

theorem no_paired (U : C.SideBase S f p q d l) (hlt : l ≠ t) (B : C.ShortSpoke T g k b s j) :
    False := by
  have hst : s ≠ t := by
    rintro rfl
    obtain ⟨_, hs, hf⟩ := common_vertex_in_triangle J.contact (by simp : s ∈ _) (by simp : f ∈ _)
    exact J.paired_miss h A hrt H J.first _ hs hf
  have hrs : r ≠ s := by
    rintro rfl
    obtain ⟨_, hs, he⟩ := common_vertex_in_triangle A.triangle (by simp : r ∈ _) (by simp : e ∈ _)
    exact J.paired_miss h A hrt H A.second _ hs he
  obtain rfl := J.unshared_different h A U B hrt hlt hst hrs
  obtain ⟨_, hs, hp⟩ := common_vertex_in_triangle U.triangle (by simp : l ∈ _) (by simp : p ∈ _)
  exact J.paired_miss h A hrt H U.edge _ hs hp

end PriorityJoin
end Tuza.ColorPlan

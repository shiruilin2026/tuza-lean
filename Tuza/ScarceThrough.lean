import Tuza.ScarceGuard

/-! # Opposite marks at a shared block force the same chord -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t n : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)

theorem Separate.via (hf : IsFeasible (triangles G) F) (H : C.Separate r s)
    (h₁ : ¬ C.Separate r t) (h₂ : ¬ C.Separate s t) : False := by
  unfold Separate at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨i,hi,hri,hti⟩ := h₁
  obtain ⟨j,hj,hsj,htj⟩ := h₂
  obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1 (mem_filter.mp (C.sub hj)).1 hti htj
  exact H i hi hri hsj

namespace GuardLink
include h J

theorem cross_chord (hg : g ∈ tri u v x) (hm : m ∈ tri u w y)
    (hα : α ∈ g) (hβ : β ∈ m) (hi : i ∈ C.B) (hc : s(α,β) ∈ C.zone i) :
    α = x ∧ β = y := by
  have h₁ := endpoint_of_tri hg hα
  have h₂ := endpoint_of_tri hm hβ
  have he := C.zone_edge h.feasible (mem_filter.mp (C.sub hi)).1 hc
  have hne : α ≠ β := (show G.Adj α β from he).ne
  have ht : C.Tag s(α,β) (C.extra i) :=
    .inr ⟨i,hi,rfl,by rwa [zone,ite_eq_left hi] at hc⟩
  have hx : α ≠ u := by
    rintro rfl
    exact C.tag_out h.feasible ht (IsFeasible.single_sub (C.single_ordinary J.right)
      (triangle_ends ((h.feasible.valid _ J.right).subset (mem_singleton_self _))
        J.second hm (by simp) hβ hne))
  have hy : β ≠ u := by
    rintro rfl
    exact C.tag_out h.feasible ht (IsFeasible.single_sub (C.single_ordinary J.left)
      (triangle_ends ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
        hg J.first hα (by simp) hne))
  have hv : C.Tag s(v,w) s(v,w) := .inl ⟨J.outer,rfl⟩
  have hw := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
  have hβ' : β ≠ w := by
    rintro rfl
    have hh := C.unique_tagged_end h J.left hg J.first hα (by simp) ht hv he hw
    exact J.outer (hh ▸ C.block_subset_extended hi (by rwa [zone,ite_eq_left hi] at hc))
  have hα' : α ≠ v := by
    rintro rfl
    have hh := C.unique_tagged_end h J.right hm J.second hβ (by simp : w ∈ _)
      (show C.Tag s(β,α) (C.extra i) by rw [eq_swap]; exact ht)
      (show C.Tag s(w,α) s(α,w) by rw [eq_swap]; exact hv)
      (by rw [eq_swap]; exact he) (by rw [eq_swap]; exact hw)
    exact J.outer (hh ▸ C.block_subset_extended hi (by rwa [zone,ite_eq_left hi] at hc))
  grind only

theorem shared_chord (A : C.SideBase (tri u v x) s(u,v) g a d r)
    (H : C.SideBase (tri u w y) s(u,w) m b e s) (hs : ¬C.Separate s r) (ha : Apart s r) :
    ¬ C.Separate r s(x,y) := by
  unfold Separate at hs
  push Not at hs
  obtain ⟨i,hi,hsi,hri⟩ := hs
  obtain ⟨α,hα,ha'⟩ := common_vertex_in_triangle A.triangle (by simp : g ∈ _) (by simp : r ∈ _)
  obtain ⟨β,hβ,hb'⟩ := common_vertex_in_triangle H.triangle (by simp : m ∈ _) (by simp : s ∈ _)
  have hne : α ≠ β := fun h => ha β hb' (h ▸ ha')
  obtain ⟨hi',hc⟩ := mem_filter.mp (C.sub hi)
  have ho : s(α,β) ∈ C.zone i := by
    rw [zone,ite_eq_left hi]
    exact (h.feasible.valid _ hi').block_pair hc (C.closes _ hi).1
      (zone_on hri ha') (zone_on hsi hb') hne
  obtain ⟨rfl,rfl⟩ := J.cross_chord h A.edge H.edge hα hβ hi ho
  exact fun h => h i hi hri ho

end GuardLink

namespace MarkedGuard
variable (B : C.MarkedGuard u v x w y a d r b e s)
include h hi J B

theorem retained_chord (A : C.SideBase (tri u v x) s(u,v) g p l t)
    (h₁ : Retained s(v,w) p t a r) (h₂ : Retained s(v,w) p t b s) (ht : t ≠ s(v,w)) :
    ¬ C.Separate t s(x,y) := by
  have D := J.flip.marked_pair h hi B.first A B.left
    (show Retained s(v,w) a r p t from ⟨ht,h₁.fixed.symm,h₁.base.symm⟩)
  have E := J.flip.marked_pair h hi B.second A B.right
    (show Retained s(v,w) b s p t from ⟨ht,h₂.fixed.symm,h₂.base.symm⟩)
  obtain ⟨i,hi,hdi,_⟩ := B.first.ord_input h J.right
  have hei := B.pair.at_ordinary h.feasible hi hdi
  by_cases hd : C.Clashes d l
  · have he : ¬ C.Clashes e l := fun he => Clashes.meet h.feasible (C.calls_free h.feasible A.call)
      hd.flip he.flip B.pair.ends
    exact J.shared_chord h A B.second (E he).1 ((E he).2
      ⟨i,hi,hei,hd.flip.at_book h.feasible hi hdi⟩)
  have he : C.Clashes e l := by_contra fun he =>
    B.separate.via h.feasible (D hd).1 (E he).1
  exact J.shared_chord h A B.first (D hd).1 ((D hd).2
    ⟨i,hi,hdi,he.flip.at_book h.feasible hi hei⟩)

end MarkedGuard

end
end Tuza.ColorPlan


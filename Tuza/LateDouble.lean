import Tuza.LateG
import Tuza.LateExclusion
import Tuza.BaseGuardPair

/-! # Doubled options (§21)

Coordinate the two shared exterior colors on a pair of demands.
Their tips are outside each adjacent single. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


structure DoubleOption (C : ColorPlan G F) (α x y u v : V) : Prop where
  single : {tri α x y} ∈ F
  xu : C.TicketUse x u α
  xv : C.TicketUse x v α
  yu : C.TicketUse y u α
  yv : C.TicketUse y v α
  ne : u ≠ v

namespace DoubleOption
variable (D : C.DoubleOption α x y u v) (J : C.PriorityJoin (tri α x y) T f g t)
    (B : C.SideContact T g k b s) (hf : IsFeasible (triangles G) F)

theorem from_options (hs : {tri α x y} ∈ F)
    (hr : C.ExteriorOption s(α, x) r) (hr' : C.ExteriorOption s(α, y) r)
    (hxy : x ≠ y) : ∃ u, r = s(α, u) ∧ C.TicketUse x u α ∧ C.TicketUse y u α := by
  obtain ⟨_, _, A⟩ := hr.side (by simp [tri] : s(α, x) ∈ tri α x y) (show s(α, x) ≠ s(α, y) by
    simp only [ne_eq, Sym2.eq_iff]; grind only)
  obtain ⟨_, _, P⟩ := hr'.side (tip_edge α x y) (show s(α, y) ≠ s(α, x) by
    simp only [ne_eq, Sym2.eq_iff]; grind only)
  obtain ⟨u, rfl, rfl, rfl⟩ := two_red_sides hs hr.1 A.triangle P.triangle hxy
  have H : TicketOuter G F α u := ⟨triangle_subset_edges G A.triangle (by simp : s(α, u) ∈ _), hr.1⟩
  exact ⟨_, rfl, ⟨⟨_, A.call⟩, TicketSingle.rev ⟨_, hs, A.edge⟩, H.rev⟩,
    ⟨⟨_, P.call⟩, TicketSingle.rev ⟨_, hs, P.edge⟩, H.rev⟩⟩

include hf in
theorem of_two (hs : {tri α x y} ∈ F)
    (hh : Two (fun r => C.ExteriorOption s(α, x) r ∧ C.ExteriorOption s(α, y) r)) :
    ∃ u v, C.DoubleOption α x y u v := by
  have hxy := (show G.Adj x y from hf.occupied_edges
    (IsFeasible.single_sub hs (by simp [tri] : s(x, y) ∈ _))).ne
  obtain ⟨_, _, ⟨ha, hb⟩, ⟨hc, hd⟩, hne⟩ := hh
  obtain ⟨u, rfl, A, B⟩ := from_options hs ha hb hxy
  obtain ⟨v, rfl, H, K⟩ := from_options hs hc hd hxy
  exact ⟨_, _, hs, A, H, B, K, fun he => hne (by rw [he])⟩

include D

theorem swap : C.DoubleOption α y x u v :=
  ⟨by rw [tri_swap_last]; exact D.single, D.yu, D.yv, D.xu, D.xv, D.ne⟩

theorem flip : C.DoubleOption α x y v u :=
  ⟨D.single, D.xv, D.xu, D.yv, D.yu, D.ne.symm⟩

theorem red_ne : s(α, u) ≠ s(α, v) := by
  simp only [ne_eq, Sym2.eq_iff]
  have := D.ne
  grind only

include hf

theorem different : s(α, x) ≠ s(α, y) := by
  have hxy := (show G.Adj x y from hf.occupied_edges
    (IsFeasible.single_sub D.single (by simp [tri] : s(x, y) ∈ _))).ne
  simp only [ne_eq, Sym2.eq_iff]
  grind only

theorem left (hne : s(α, x) ≠ f) (hc : C.Calls s(x, u) d) :
    C.SideBase (tri α x y) f s(α, x) s(x, u) d s(α, u) :=
  ⟨by simp [tri], hne, by rw [←tri_edges, tri_rotate]; exact D.xu.triangle hf, hc,
    .inl D.xu.red.rev.out⟩

omit hf in
include h hinj in
theorem paired (hc : C.Calls s(x, v) l) (ha : C.Calls s(y, u) j) : C.Paired l j := by
  have A := D.flip.left h.feasible (D.different h.feasible) hc
  have H := D.swap.left h.feasible (D.different h.feasible).symm ha
  exact C.two_base_contacts h hinj D.single A.edge (tip_edge _ _ _) A.other A.triangle
    H.triangle rfl rfl A.call H.call A.red H.red (.inl ⟨D.xv.red.rev.out, rfl⟩)
    (.inl ⟨D.yu.red.rev.out, rfl⟩) D.red_ne.symm

include J

theorem out (hk : k ∈ T) : u ∉ k := by
  intro hu
  obtain ⟨z, hzf, hzg⟩ := common_vertex_in_triangle J.contact (by simp : f ∈ _) (by simp : g ∈ _)
  have H (hne : z ≠ u) : TicketSingle F z u :=
    ⟨_, J.right, triangle_ends ((hf.valid _ J.right).subset (mem_singleton_self _))
      J.second hk hzg hu hne⟩
  rcases endpoint_of_tri J.first hzf with rfl|rfl|rfl
  · exact (H D.xu.red.rev.adj.ne).no_outer D.xu.red.rev
  · exact D.xu.base.no_single hf (H (D.xu.base.adj hf).ne)
  exact D.yu.base.no_single hf (H (D.yu.base.adj hf).ne)

theorem red_out : s(α, u) ≠ t := by
  have hfg : f ≠ g := fun he => disjoint_left.mp (J.separate hf) J.first (he.symm ▸ J.second)
  rintro rfl
  rcases triangle_two_edges J.contact (by simp : s(α, u) ∈ _) (by simp : u ∈ _)
      (by simp) (by simp) hfg with hf'|hg
  · rcases endpoint_of_tri J.first hf' with rfl|rfl|rfl
    · exact D.xu.red.adj.ne rfl
    · exact (D.xu.base.adj hf).ne rfl
    exact (D.yu.base.adj hf).ne rfl
  exact D.out J hf J.second hg

include B

theorem collision (H : ¬ Retained t b s s(x, u) s(α, u)) : u ∈ b ∧ u ∈ s := by
  have ht : u ∉ k := D.out J hf B.edge
  have h₁ : k ≠ b := ne_of_mem_of_not_mem B.edge (B.out hf J.right).1
  have h₂ : k ≠ s := ne_of_mem_of_not_mem B.edge (B.out hf J.right).2
  by_cases hs : s(α, u) = s
  · have hu : u ∈ s := by rw [←hs]; simp
    exact ⟨(triangle_two_edges B.triangle (by simp) hu (by simp) (by simp) h₁).resolve_left ht, hu⟩
  have he : s(x, u) = b := by_contra fun he => H ⟨D.red_out J hf, hs, he⟩
  have hu : u ∈ b := by rw [←he]; simp
  exact ⟨hu, (triangle_two_edges B.triangle (by simp) hu (by simp) (by simp) h₂).resolve_left ht⟩

theorem alternative (H : ¬ Retained t b s s(x, u) s(α, u)) : Retained t b s s(x, v) s(α, v) := by
  obtain ⟨hb, hs⟩ := D.collision J B hf H
  refine ⟨D.flip.red_out J hf, ?_, ?_⟩
  · rintro rfl
    exact (Sym2.mem_iff.mp hs).elim D.xu.red.adj.ne D.ne
  rintro rfl
  exact (Sym2.mem_iff.mp hb).elim (D.xu.base.adj hf).ne.symm D.ne

end DoubleOption
end Tuza.ColorPlan

import Tuza.ScarceShort

/-! # Short-spoke neighbors at B and C (§20) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.OptionSide S f e)
    (B : C.ShortSpoke T g k b s j) (hst : s ≠ t)
include J h hinj B A hst

theorem short_two : ¬ Three (C.ExteriorOption e) := by
  rintro ⟨r,q,p,hr,hq,hp,h₁,h₂,h₃⟩
  have H := A.no_basic_spoke h J.left J.first
  have P := J.fixed_room h (B.side_contact) A.empty B.outer hst A.edge A.other
  obtain ⟨_,_,_,_,_,_,U,Z,h₄,h₅,hd,_⟩ := P.pair h hinj A.edge A.other
    ⟨r,q,p,hr.2,hq.2,hp.2,h₁,h₂,h₃⟩
  exact J.no_two_short h U Z B hst h₄ h₅ hd (J.short_input_ne h U B A.empty H hst)
    (J.short_input_ne h Z B A.empty H hst)

theorem short_collision :
    ∃ a d r, C.SideBase S f e a d r ∧ r ∉ extended G F ∧ (r = t ∨ r = s) := by
  obtain ⟨r,p,hr,hp,hne⟩ := A.two
  obtain ⟨a,d,U⟩ := hr.side A.edge A.other
  obtain ⟨a',d',Z⟩ := hp.side A.edge A.other
  by_cases h₁ : r = t ∨ r = s
  · exact ⟨_,_,_,U,hr.1,h₁⟩
  by_cases h₂ : p = t ∨ p = s
  · exact ⟨_,_,_,Z,hp.1,h₂⟩
  push Not at h₁ h₂
  have H := A.no_basic_spoke h J.left J.first
  exact (J.no_two_short h U Z B hst ⟨h₁.1,h₁.2,U.no_spoke B.ordinary⟩
    ⟨h₂.1,h₂.2,Z.no_spoke B.ordinary⟩ (U.apart h hinj Z hr.1 hp.1 hne)
    (J.short_input_ne h U B A.empty H hst) (J.short_input_ne h Z B A.empty H hst)).elim

end PriorityJoin

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include h J

/-- A basic on the two short edges has exterior red yz. If z were
on the other single, the partner on the second short demand would
be an exterior edge or would make a forbidden basic contact. -/
theorem paired_away (A : C.NoBasicOff S f) (H : C.PairedShortKeys T g s) (hp : p ∈ S) : Apart s p := by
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
  exact A _ hvx (by rw [ne_eq, Sym2.eq_iff]; grind only) _ ⟨J.outer, _, hb, hlt⟩

theorem paired_ne (A : C.NoBasicOff S f) (H : C.PairedShortKeys T g s) : s ≠ t := by
  rintro rfl
  obtain ⟨_,hs,hf⟩ := common_vertex_in_triangle J.contact (by simp : s ∈ _) (by simp : f ∈ _)
  exact J.paired_away h A H J.first _ hs hf

variable (A : C.OptionSide S f e) (B : C.ShortSpoke T g k b s j)
include hinj A

theorem mixed_needed (D : C.Giant T g k n b s j) (hb : s = t → ¬ C.MarkedAdditions T g) :
    C.ExteriorOption e t := by
  by_cases hs : s = t
  · obtain ⟨_,_,_,_,U,ho⟩ := side_of_not_marked (hb hs)
    subst s
    have W := J.flip
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := W.shape h.feasible
    exact (W.issued_bc h hinj D hn U ho A).2.2
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  exact (J.mixed h hinj A D hn hs).2.2.1

include B

theorem short_red (hst : s ≠ t) : C.ExteriorOption e t ∨ C.ExteriorOption e s := by
  obtain ⟨_,_,_,U,ho,rfl|rfl⟩ := J.short_collision h hinj A B hst
  · exact .inl (U.exterior ho)
  exact .inr (U.exterior ho)

theorem long_short (H : C.LongEndpoint T g k b s t j) :
    (C.exteriorBases e).card = 2 ∧
      (C.ExteriorOption e t ∨ (C.OriginalShort T g k ∧ C.ExteriorOption e s)) := by
  by_cases hst : s = t
  · subst s
    rcases H with H|H|⟨⟨_,D⟩,hd⟩
    · exact (H.2 rfl).elim
    · exact (J.paired_ne h A.empty H rfl).elim
    have W := J.flip
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := W.shape h.feasible
    exact ⟨(W.merged_issued_bc h hinj hn D (hd rfl) A).1, .inl (J.mixed_needed h hinj A D hd)⟩
  refine ⟨A.card_two J.left (J.short_two h hinj A B hst),?_⟩
  rcases H with H|H|⟨⟨_,D⟩,hd⟩
  · exact (J.short_red h hinj A B hst).imp_right (fun hs => ⟨H.1,hs⟩)
  · rcases J.short_red h hinj A B hst with hs|hs
    · exact .inl hs
    obtain ⟨_,_,U⟩ := hs.side A.edge A.other
    exact (U.avoid_red (J.paired_away h A.empty H A.edge).symm rfl).elim
  exact .inl (J.mixed_needed h hinj A D hd)

end PriorityJoin
end Tuza.ColorPlan

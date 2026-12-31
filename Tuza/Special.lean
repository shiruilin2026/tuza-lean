import Tuza.SpecialSymmetric

/-! # A nonspecial ordinary base is compulsory (Lemma 7.1)

The books may be selected at any singles satisfying the witness
conditions of SpecialLists. There is at most one selection per single.
The statement allows an arbitrary subset of such selections.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {x y z u v w : V} {e f : Sym2 V}

/-- Selected ordinary books, with a qualifying single for each
closing, and with at most one selection per single. -/
structure SpecialBooks (C : ColorPlan G F) (D : GroupFamily (Sym2 V)) : Prop where
  ordinary : D ⊆ books (F \ C.B)
  site : ∀ P ∈ D, ∃ x y z, {tri x y z} ∈ F ∧ s(x,y) ∈ closings G P ∧ C.SpecialLists x y z
  unique : ∀ S, {S} ∈ F → ∀ P ∈ D, ∀ Q ∈ D, ∀ e ∈ S, e ∈ closings G P →
    ∀ f ∈ S, f ∈ closings G Q → P = Q

namespace SpecialBooks
variable (M : C.SpecialBooks D)
include M

theorem sub : bases D ⊆ bases (F \ C.B) := by
  intro e he
  obtain ⟨P,hp,hf⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨P,M.ordinary (mem_filter.mp hp).1,hf⟩

theorem frame (ht : tri u v w ∈ triangles G) (hu : s(u,v) ∈ bases D)
    (he : s(u,w) ∉ extended G F) :
    ∃ P ∈ D, ∃ x y z, C.SpecialFrame P u v w x y z ∧ C.SpecialLists x y z := by
  obtain ⟨P,hp,hf⟩ := mem_biUnion.mp hu
  have hm := (mem_filter.mp hp).1
  obtain ⟨x,y,z,hs,hc,L⟩ := M.site P hm
  exact ⟨P,hm,x,y,z,⟨⟨hs,M.ordinary hm,hf,hc⟩,ht,he⟩,L⟩

/-- Oriented edge version. The edge opposite u is an unselected base. -/
theorem other_base (h : IsOptimal (triangles G) F) (ht : tri u v w ∈ triangles G)
    (hu : s(u,v) ∈ bases D) (he : s(u,w) ∉ extended G F) :
    s(v,w) ∈ bases (F \ C.B) \ bases D := by
  obtain ⟨P,hp,x,y,z,X,L⟩ := M.frame ht hu he
  refine mem_sdiff.mpr ⟨X.other_ordinary_base h L,?_⟩
  intro hv
  have ht' : tri w v u ∈ triangles G := by rw [tri_rotate,tri_swap]; exact ht
  obtain ⟨Q,hq,a,b,j,Y,R⟩ := M.frame ht' (by rw [Sym2.eq_swap]; exact hv)
    (by rw [Sym2.eq_swap]; exact he)
  have hne : tri x y z ≠ tri a b j := by
    intro heq
    have hpq := M.unique _ X.single P hp Q hq _ (by simp [tri]) X.closing _
      (by rw [heq]; simp [tri]) Y.closing
    subst Q
    obtain ⟨hi,hic⟩ := mem_filter.mp X.book
    have hc := (h.feasible.valid _ (mem_sdiff.mp hi).1).fixed_card (triangles_triple G)
    rw [ite_eq_left hic] at hc
    have eq := card_le_one.mp (by omega : (fixedEdges P).card ≤ 1) _ X.base _ Y.base
    have hn := tri_distinct ht
    rw [Sym2.eq_iff] at eq
    grind only
  exact (show C.Twin P Q u v w x y z a b j from ⟨X,Y,hne⟩).impossible h L R

/-- Lemma 7.1. Every triangle meeting a selected base and containing
an exterior edge meets an ordinary base outside the selection. -/
theorem special (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hb : ¬ Disjoint T (bases D)) (he : ¬ T ⊆ extended G F) :
    ¬ Disjoint T (bases (F \ C.B) \ bases D) := by
  obtain ⟨e,het,hed⟩ := not_disjoint_iff.mp hb
  obtain ⟨f,hft,hf⟩ := not_subset.mp he
  have heo : e ∈ occupied (F \ C.B) := by
    obtain ⟨P,hp,hep⟩ := mem_biUnion.mp (M.sub hed)
    exact support_subset_occupied (mem_filter.mp hp).1 (fixed_subset _ hep)
  have hne : e ≠ f := fun heq => hf (heq ▸ mem_union_left _ (in_old_support heo))
  obtain ⟨u,v,w,rfl,rfl,rfl⟩ := triangle_common_order ht het hft hne
  exact not_disjoint_iff.mpr ⟨s(v,w),by simp [tri],M.other_base h ht hed hf⟩

theorem covered_or_extended (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hb : ¬ Disjoint T (bases D)) :
    T ⊆ extended G F ∨ ∃ e ∈ T, e ∈ bases (F \ C.B) \ bases D :=
  or_iff_not_imp_left.mpr fun he => not_disjoint_iff.mp (M.special h ht hb he)

end SpecialBooks
end Tuza.ColorPlan

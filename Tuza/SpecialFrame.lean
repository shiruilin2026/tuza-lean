import Tuza.SpecialTrade

/-! # A book with its closing in a single (§7.1) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P : PageGroup (Sym2 V)}
    {x y z u v w a t q : V} {r s : Sym2 V}

/-- The chosen book has base uv, closing xy and single xyz. -/
structure ClosingSite (C : ColorPlan G F) (P : PageGroup (Sym2 V)) (u v x y z : V) : Prop where
  single : {tri x y z} ∈ F
  book : P ∈ books (F \ C.B)
  base : s(u,v) ∈ fixedEdges P
  closing : s(x,y) ∈ closings G P

/-- A test triangle with one exterior edge. -/
structure SpecialFrame (C : ColorPlan G F) (P : PageGroup (Sym2 V))
    (u v w x y z : V) : Prop extends C.ClosingSite P u v x y z where
  triangle : tri u v w ∈ triangles G
  exterior : s(u,w) ∉ extended G F

theorem OpenTip.off (ht : C.OpenTip a z t r) (h : IsFeasible (triangles G) F)
    (hs : {tri x y z} ∈ F) (he : s(a,z) ∈ tri x y z) : Off t x y z := by
  obtain ⟨k,hk⟩ := ht.classed
  obtain ⟨f,_,heq⟩ := ht.edge
  have hm := ht.ends heq
  exact Adjacent.off (C.tip_outside h hs he (heq ▸ ht.triangle) hk hm.1 hm.2)

theorem OpenTip.separate_demands (ht : C.OpenTip x z t r) (hq : C.OpenTip y z q s)
    (h : IsFeasible (triangles G) F) (hs : {tri x y z} ∈ F) (hne : t ≠ q) :
    Disjoint (tri x z t) (tri y z q) := by
  have h₁ := ht.off h hs (tip_edge _ _ _)
  have h₂ := hq.off h hs (by simp [tri])
  have hxy := (tri_distinct ((h.valid _ hs).subset (mem_singleton_self _))).1
  simp only [Off] at h₁ h₂
  simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    Sym2.eq_iff]
  grind only

theorem expose_separated (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
    (hr : ∃ k, C.Tag r k) (hs : ∃ l, C.Tag s l) (hsep : C.Separate r s) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      r ∉ occupied H ∧ s ∉ occupied H := by
  have hz (i) (hi : i ∈ C.B) : (({r,s} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have hn := hsep i hi
    refine card_le_one.mpr fun a ha b hb => ?_
    simp only [mem_inter,mem_insert,mem_singleton] at ha hb
    grind only
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_sparse h hz
  obtain ⟨_,hr⟩ := hr
  obtain ⟨_,hs⟩ := hs
  exact ⟨H,ho,hsub,hback,hfree r (by simp) (C.tag_out h.feasible hr),
    hfree s (by simp) (C.tag_out h.feasible hs)⟩

namespace ClosingSite
variable (J : C.ClosingSite P u v x y z)
include J

theorem reverse : C.ClosingSite P v u x y z :=
  ⟨J.single,J.book,by rw [Sym2.eq_swap]; exact J.base,J.closing⟩

theorem swap : C.ClosingSite P u v y x z :=
  ⟨by rw [tri_swap]; exact J.single,J.book,J.base,by rw [Sym2.eq_swap]; exact J.closing⟩

theorem spoke (h : IsFeasible (triangles G) F) : s(u,x) ∈ support P := by
  obtain ⟨hi,hc⟩ := mem_filter.mp J.book
  exact ((h.valid _ (mem_sdiff.mp hi).1).base_to_tip hc J.base J.closing (by simp) (by simp)).2

theorem spoke_ordinary (h : IsFeasible (triangles G) F) : s(x,u) ∈ occupied (F \ C.B) := by
  rw [Sym2.eq_swap]
  exact support_subset_occupied (mem_filter.mp J.book).1 (J.spoke h)

theorem base_outside (h : IsFeasible (triangles G) F) : Off u x y z := by
  obtain ⟨hi,hc⟩ := mem_filter.mp J.book
  have hx := J.spoke h
  have hy := J.swap.spoke h
  have hu : u ≠ z := by
    rintro rfl
    have hn : P ≠ {tri x y u} := by rintro rfl; simp at hc
    exact disjoint_left.mp (h.disjoint (mem_sdiff.mp hi).1 J.single hn) hx (by simp [tri])
  exact ⟨(show G.Adj u x from h.support_edge (mem_sdiff.mp hi).1 hx).ne,
    (show G.Adj u y from h.support_edge (mem_sdiff.mp hi).1 hy).ne,hu⟩

theorem rotate (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H) :
    ∃ A, Shifted G H A P (tri x y z) s(x,y) := by
  have hp := mem_filter.mp J.book
  exact ho.shift_special (hsub (C.single_ordinary J.single)) (mem_filter.mpr ⟨hsub hp.1,hp.2⟩)
    (by simp [tri]) J.closing

/-- A witness on either demand is usable after the rotation. -/
theorem paid (h : IsFeasible (triangles G) F) (ho : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) (L : Shifted G H A P (tri x y z) s(x,y))
    (ha : a = x ∨ a = y) (w : C.FreedTip H a z t) :
    Disjoint (tri a z t) (occupied A) ∨ HasPartner A (tri a z t) := by
  have hS := tri_distinct ((h.valid _ J.single).subset (mem_singleton_self _))
  have he : s(a,z) ∈ tri x y z := by rw [book_sides]; rcases ha with rfl|rfl <;> simp
  have hn : s(a,z) ≠ s(x,y) := by simp only [Ne,Sym2.eq_iff]; grind only
  refine w.after_turn L.feasible L.support ?_ (L.demands _ he hn)
  obtain ⟨r,ht,_⟩ := w
  have ht' := ht.off h J.single he
  intro f hf hft hb
  have hne : f ≠ s(x,y) := by
    rintro rfl
    simp only [Off] at ht'
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at hft
    grind only
  exact C.retain_nonbase ho hsub (Subset.refl _) hf ((mem_insert.mp (L.bases_sub hb)).resolve_left hne)

end ClosingSite

namespace SpecialFrame
variable (J : C.SpecialFrame P u v w x y z)
include J

theorem swap : C.SpecialFrame P u v w y x z := ⟨J.toClosingSite.swap,J.triangle,J.exterior⟩

theorem outside (h : IsFeasible (triangles G) F) : x ≠ w ∧ y ≠ w := by
  have hn : ∀ a, s(u,a) ∈ support P → a ≠ w := fun _ ha heq =>
    J.exterior (mem_union_left _ (support_subset_occupied
      (mem_sdiff.mp (mem_filter.mp J.book).1).1 (heq ▸ ha)))
  exact ⟨hn x (J.toClosingSite.spoke h),hn y (J.toClosingSite.swap.spoke h)⟩

theorem disjoint (h : IsFeasible (triangles G) F) (ha : a = x ∨ a = y)
    (ht : z = w → t ≠ u ∧ t ≠ v) : Disjoint (tri u v w) (tri a z t) := by
  have hu := J.toClosingSite.base_outside h
  have hv := J.toClosingSite.reverse.base_outside h
  have hw := J.outside h
  simp only [Off] at hu hv
  simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    Sym2.eq_iff]
  grind only

theorem clear_base (L : Shifted G H A P (tri x y z) s(x,y)) : s(u,v) ∉ occupied A :=
  L.base _ J.base

theorem clear_exterior (hback : occupied H ⊆ extended G F)
    (L : Shifted G H A P (tri x y z) s(x,y)) : s(u,w) ∉ occupied A :=
  fun hm => J.exterior (hback (L.support hm))

end SpecialFrame
end Tuza.ColorPlan

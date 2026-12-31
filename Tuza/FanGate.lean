import Tuza.Guard
import Tuza.LengthSelection

/-! # A fan with a single paired partner and a possible choice (§10.2)

The names agree with the guard lemmas. The fan is uvx, with apex v,
paired tip w and long edge ux. The adjacent single is uwy.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {u v x w y p z : V} {i j : PageGroup (Sym2 V)} {s : Sym2 V}

structure FanGate (C : ColorPlan G F) (u v x w y : V) : Prop where
  single : {tri u v x} ∈ F
  other : {tri u w y} ∈ F
  ne : tri u v x ≠ tri u w y
  lengths : C.FanLengths v u x w
  outer : s(v,w) ∉ extended G F
  triad : {s(u,v),s(u,w),s(v,w)} ∈ triangles G
  mate : s(x,w) ∈ core (F \ C.B)

namespace FanGate
variable (J : C.FanGate u v x w y) (h : IsFeasible (triangles G) F)
  (R : C.OrdinaryChoice v x p i j)
include J

theorem tag : C.Tag s(v,w) s(v,w) := .inl ⟨J.outer,rfl⟩

theorem deleted (hsub : F \ C.B ⊆ H) :
    ({{tri u v x},{tri u w y}} : GroupFamily _) ⊆ H ∧
    score {{tri u v x},{tri u w y}} = 6 := by
  have hn : ({tri u v x} : PageGroup _) ≠ {tri u w y} :=
    fun he => J.ne (singleton_injective he)
  refine ⟨insert_subset (hsub (C.single_ordinary J.single))
    (singleton_subset_iff.mpr (hsub (C.single_ordinary J.other))),?_⟩
  simp [score,books,hn]

include h

theorem sep : Disjoint (tri u v x) (tri u w y) := by
  simpa using (show Disjoint (support {tri u v x}) (support {tri u w y}) from
    h.disjoint J.single J.other (by simpa using J.ne))

theorem distinct : [u,v,x,w,y].Nodup := by
  have h₁ := tri_distinct ((h.valid _ J.single).subset (mem_singleton_self _))
  have h₂ := tri_distinct ((h.valid _ J.other).subset (mem_singleton_self _))
  have hd := J.sep h
  simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
    mem_singleton,Sym2.eq_iff] at hd
  simp
  grind only

theorem through_w {I b d} (hb : I ∈ books (F \ C.B))
    (hf : s(w,b) ∈ fixedEdges I) (hd : d ∈ closings G I) :
    v ∉ d ∧ x ∉ d := by
  have ho := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  constructor
  · intro hv
    have hwv := (ho.tip_spoke hb hf hd hv).1
    rw [Sym2.eq_swap] at hwv
    exact C.tag_out h J.tag (support_subset_occupied (mem_filter.mp hb).1 hwv)
  intro hx
  have hn := (ho.tip_spoke hb hf hd hx).2
  rw [Sym2.eq_swap] at hn
  exact hn J.mate

include R

theorem choice_out : p ∉ ({u,v,x,w} : Finset V) := by
  have hn := tri_distinct R.triangle
  have hpu : p ≠ u := by
    rintro rfl
    exact R.first_spoke (mem_biUnion.mpr ⟨_,C.single_ordinary J.single,
      by rw [fixed_single,Sym2.eq_swap]; simp [tri]⟩)
  have hpw : p ≠ w := by
    rintro rfl
    exact C.tag_out h J.tag (support_subset_occupied (mem_filter.mp R.left).1 R.first)
  simp
  grind only

theorem witness_out (A : C.BasicTipKey u x z s) :
    z ∉ ({u,v,x,w,p} : Finset V) := by
  have hn := tri_distinct A.1
  have hsz := A.openTip.side
  have hzw : z ≠ w := by
    rintro rfl
    apply A.2.1
    apply mem_union_left
    rcases hsz with rfl|rfl
    · exact IsFeasible.single_sub J.other (by simp [tri])
    exact in_old_support (core_subset _ J.mate)
  have hzv : z ≠ v := by
    rintro rfl
    apply A.2.1
    apply mem_union_left
    apply IsFeasible.single_sub J.single
    rcases hsz with rfl|rfl
    · simp [tri]
    rw [Sym2.eq_swap]; simp [tri]
  have hzp : z ≠ p := by
    rintro rfl
    have he : s = s(u,z) := hsz.resolve_right fun he => A.2.1 (mem_union_left _
      (he.symm ▸ support_subset_occupied (mem_sdiff.mp (mem_filter.mp R.right).1).1 R.second))
    subst s
    have hsp : C.OrdinarySpoke s(v,z) := ⟨_,R.left,R.first,R.first_spoke⟩
    have hvu : G.Adj v u := triangle_subset_edges G
      ((h.valid _ J.single).subset (mem_singleton_self _)) (show s(v,u) ∈ _ by rw [Sym2.eq_swap]; simp [tri])
    have hvz : G.Adj v z := triangle_subset_edges G R.triangle (tip_edge _ _ _)
    have htri := triangle_mem G hvu (triangle_subset_edges G A.1 (tip_edge _ _ _)) hvz.symm
    have hx : C.HasBasicTip v u z :=
      ⟨_,htri,A.2.1,_,hsp.nonbase,book_sides _ _ _⟩
    exact hzw ((J.lengths.first_tip z).mp hx)
  simp
  grind only

end FanGate
end Tuza.ColorPlan

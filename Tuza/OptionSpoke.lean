import Tuza.TwinRows
import Tuza.EqualTargets
import Tuza.BookRows
import Tuza.GuardContact

/-! # Input checks for an option against a spoke (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    {u v w x y c z : V}
    (h : IsOptimal (triangles G) F)

def NoBasicSpoke (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ S, ∀ T, ¬ C.BasicSpoke e T

theorem NoBasicSpoke.of_partners (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (h₁ : C.NoBasicOff S f) (h₂ : ∀ T ∈ C.basicTriangles f, SinglePartner F S T) :
    C.NoBasicSpoke S := by
  rintro e he T ⟨ht,a,r,ha,hr,rfl⟩
  have hef : e = f := by_contra fun hn => h₁ e he hn r ⟨hr,a,ha.nonbase,ht⟩
  subst e
  obtain ⟨P,hP,hne,hm⟩ := h₂ _ (C.mem_basicTriangles.mpr ⟨ht,a,ha.nonbase,r,hr,rfl⟩)
  obtain ⟨q,hq,hqP⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact hne (singleton_injective (hf.owner hP hs (show q ∈ _ by simpa using hqP)
      (by simpa using he)))
  · exact ha.off_ordinary_core (mem_biUnion.mpr ⟨_,C.single_ordinary hP,by simpa using hqP⟩)
  · exact hr (mem_union_left _ (IsFeasible.single_sub hP hqP))

theorem Calls.leg (A : C.Calls a d) (hf : IsFeasible (triangles G) F)
    (hx : x ∈ a) (hy : y ∈ d) :
    C.OrdinarySpoke s(x, y) ∧ ∀ j ∈ books (F \ C.B), d ∈ support j → s(x, y) ∉ support j := by
  obtain ⟨i,hi,ha,hd⟩ := A
  have hb := C.ordinary hi
  obtain ⟨hi',hic⟩ := mem_filter.mp hb
  have hiF := (mem_sdiff.mp hi').1
  have hv := hf.valid _ hiF
  have hm := (hv.base_to_tip hic ha hd hx hy).2
  refine ⟨⟨i,hb,hm,?_⟩,?_⟩
  · intro hc
    obtain ⟨j,hj,hq⟩ := mem_biUnion.mp hc
    have heq := hf.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ hq) hm
    subst j
    have hc' := hv.fixed_card (triangles_triple G)
    rw [ite_eq_left hic] at hc'
    have he := card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ ha _ hq
    exact (hv.base_to_tip hic ha hd (by rw [he]; simp : y ∈ a) hy).1 rfl
  · intro j hj hdj hj'
    have heq := hf.owner (mem_sdiff.mp (mem_filter.mp hj).1).1 hiF hj' hm
    exact (mem_closings.mp hd).2.1 (heq ▸ hdj)

theorem NoBasicSpoke.cone (A : C.NoBasicSpoke S) (hf : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (he : s(x, y) ∈ S) (hw : C.OrdinarySpoke s(x, z))
    (hyz : s(y, z) ∈ G.edgeSet) (hr : s(y, z) ∉ extended G F) : False := by
  obtain ⟨i,hi,hm,_⟩ := id hw
  have hxz : G.Adj x z := hf.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 hm
  have hxy : G.Adj x y := triangle_subset_edges G
    ((hf.valid _ hs).subset (mem_singleton_self _)) he
  exact A _ he _ ⟨triangle_mem G hxy hyz hxz.symm,_,_,hw,hr,book_sides _ _ _⟩

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (hn : [u, v, w, x, y].Nodup)
    (B : C.Giant (tri u w y) s(u, w) s(w, y) n s(y, c) s(w, c) j)
include h J hn B

/-- The exceptional placement of the input gives a third insertion
uxy, using one spoke in each of two different books. -/
theorem spoke_corner (hc : c ≠ u ∧ c ≠ v ∧ c ≠ x)
    (hw : C.OrdinarySpoke s(x, y)) (hoff : s(x, y) ∉ support j) : False := by
  obtain ⟨i,hi,hxy,_⟩ := id hw
  have hx : G.Adj u x := triangle_subset_edges G
    ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) (tip_edge _ _ _)
  have hy : G.Adj u y := triangle_subset_edges G
    ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) (tip_edge _ _ _)
  have hxy' : G.Adj x y := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 hxy
  have hY := triangle_mem G hx hxy' hy.symm
  have hD : c ≠ w ∧ c ≠ y := by
    have h₁ := (show G.Adj y c from triangle_subset_edges G B.triangle (by simp : s(y, c) ∈ _)).ne
    have h₂ := (show G.Adj w c from triangle_subset_edges G B.triangle (by simp : s(w, c) ∈ _)).ne
    exact ⟨h₂.symm,h₁.symm⟩
  let D : GroupFamily (Sym2 V) := {{tri u v x},{tri u w y}}
  let W : Finset (Sym2 V) := {s(u, v),s(u, w),s(v, w)}
  let X : Finset (Sym2 V) := {s(w, y),s(y, c),s(w, c)}
  have hd := hn
  simp at hd
  have hxw : Disjoint W X := by
    simp only [W,X,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  have hyw : Disjoint W (tri u x y) := by
    simp only [W,book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  have hyx : Disjoint X (tri u x y) := by
    simp only [X,book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  obtain ⟨hp,hcard⟩ := three_disjoint J.contact B.triangle hY hxw hyw hyx
  have scoreD : score D = 6 := by
    have hsne : {tri u v x} ≠ ({tri u w y} : PageGroup _) := by
      intro he
      exact disjoint_left.mp (J.separate h.feasible) J.first (singleton_injective he ▸ J.first)
    simp [D,score,books,hsne]
  have A : C.MergedRequests D {W,X,tri u x y} s(x, y) s(y, c) s(w, c) := by
    refine ⟨⟨insert_subset (C.single_ordinary J.left)
      (singleton_subset_iff.mpr (C.single_ordinary J.right)),by simp [D]⟩,hp,?_,.inl B.outer,?_⟩
    · rw [scoreD]
      change ({W,X,tri u x y} : Finset _).card = 3 at hcard
      rw [hcard]
    intro z hz hz'
    have hnw := ne_of_mem_of_not_mem hz' J.outer
    simp only [D,W,X,biUnion_insert,singleton_biUnion,id_eq,occupied,mem_insert,
      mem_singleton,mem_union,support_singleton,book_sides] at hz ⊢
    grind only
  exact hoff ((A.spokes h hw B.ordinary).at_book h.feasible B.book B.spoke).1

end PriorityJoin
end Tuza.ColorPlan

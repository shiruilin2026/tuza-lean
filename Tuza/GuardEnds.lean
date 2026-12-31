import Tuza.GuardArms
import Tuza.GuardSource

/-! # Excluding the vertex v and sources through u (§6.4) -/
namespace Tuza
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {I K : PageGroup (Sym2 V)}
  {u v x w y r b z : V} {d : Sym2 V}

/-- A base endpoint and a tip give a nonfixed spoke. -/
theorem IsFeasible.tip_spoke (h : IsFeasible (triangles G) F)
    (hi : I ∈ books F) (hf : s(u,r) ∈ fixedEdges I)
    (hd : d ∈ closings G I) (hv : v ∈ d) :
    s(u,v) ∈ support I ∧ s(u,v) ∉ core F := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have ha := h.valid _ hi
  have huv := ha.base_to_tip hc hf hd (by simp : u ∈ _) hv
  have hrv := ha.base_to_tip hc hf hd (by simp : r ∈ _) hv
  refine ⟨huv.2,?_⟩
  intro hm
  obtain ⟨j,hj,hf'⟩ := mem_biUnion.mp hm
  obtain rfl := h.owner hj hi (fixed_subset _ hf') huv.2
  have hcard := ha.fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hcard
  have heq := card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ hf _ hf'
  have hn := hrv.1
  rw [Sym2.eq_iff] at heq
  grind only

namespace IsOptimal

theorem guard_u (h : IsFeasible (triangles G) F)
    (hs : {tri u v x} ∈ F) (A : Side G F (tri u w y) I K u y r d) :
    v ∉ d ∧ x ∉ d := by
  obtain ⟨hi,hc⟩ := mem_filter.mp A.source
  have hne : I ≠ {tri u v x} := by rintro rfl; simp at hc
  have hdis : Disjoint (support I) (support {tri u v x}) := h.disjoint hi hs hne
  rw [support_singleton] at hdis
  exact ⟨fun hv => disjoint_left.mp hdis (h.tip_spoke A.source A.base A.closing hv).1
    (by simp [tri]), fun hx => disjoint_left.mp hdis (h.tip_spoke A.source A.base A.closing hx).1
    (tip_edge _ _ _)⟩

/-- If the source of uyr is based through y, a tip v would let us add
both uyr and vwy after rotating the source past its own spoke vy. -/
theorem guard_v_first (h : IsOptimal (triangles G) F)
    (ht : {tri u w y} ∈ F) (hw : tri u v w ∈ triangles G)
    (hwr : s(v,w) ∉ occupied F) (A : Side G F (tri u w y) I K y u r d)
    (hd : d ∉ core F) (hvr : v ≠ r) : v ∉ d := by
  intro hv
  have hT := (h.feasible.valid _ ht).subset (mem_singleton_self _)
  have hvw : G.Adj v w := triangle_subset_edges G hw (by simp [tri] : s(v,w) ∈ _)
  have hwy : G.Adj w y := triangle_subset_edges G hT (by simp [tri] : s(w,y) ∈ _)
  have hyv := (h.feasible.tip_spoke A.source A.base A.closing hv).1
  obtain ⟨hi,hc⟩ := mem_filter.mp A.source
  have hV := triangle_mem G hvw hwy (show G.Adj y v from h.feasible.support_edge hi hyv)
  have hf := off (A.off_single h.feasible ht)
  have h₁ := tri_distinct hw
  have h₂ := tri_distinct hT
  have h₃ := tri_distinct hV
  have hdis : Disjoint (tri y u r) (tri v w y) := by
    unfold Off at hf
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hp : IsPacking (triangles G) {tri y u r,tri v w y} :=
    ((empty_packing _).insert hV (by simp)).insert A.contact (by simpa using hdis)
  have hne : tri y u r ≠ tri v w y := fun heq => disjoint_left.mp hdis (tip_edge _ _ _)
    (heq ▸ tip_edge _ _ _)
  have hdP : d ∉ ({tri y u r,tri v w y} : Finset (Finset (Sym2 V))).biUnion id := by
    rw [biUnion_insert,singleton_biUnion]
    intro hm
    have hn : ColorPlan.Near (tri u w y) (tri u w y) d :=
      (mem_union.mp hm).elim
        (ColorPlan.near_left A.contact A.demand (by simp [tri]))
        (ColorPlan.near_left hV (by simp [tri] : s(w,y) ∈ _) (by simp [tri]))
    obtain ⟨z,hz,hz'⟩ := hn
    exact A.input_away h.feasible ht hz (hz'.elim id id)
  refine h.base_batch_spoke (singleton_subset_iff.mpr ht) A.source ?_ A.closing hd
    (.inl hyv) hp (empty_packing _) (by simp) hdP (by simp) ?_ (by simp) ?_ ?_
  · intro he
    obtain rfl := mem_singleton.mp he
    simp at hc
  · intro e he heo
    have hnot := A.red
    have hbase := A.base
    have hdem := A.demand
    have hwy' : s(w,y) ∈ tri u w y := by simp [tri]
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,book_sides,
      mem_insert,mem_singleton] at he
    rw [occupied_singleton,support_singleton]
    rw [Sym2.eq_swap (a := v) (b := y)] at he
    grind only
  · rw [score_single,card_pair hne,card_empty]; decide
  · exact .inr (by rw [score_single,card_pair hne,card_empty]; decide)

/-- For wyb based through y, a tip v would leave vwb with just
one occupied edge, the spoke bv. -/
theorem guard_v_second (h : IsOptimal (triangles G) F)
    (hw : tri u v w ∈ triangles G) (hwr : s(v,w) ∉ occupied F)
    (A : Side G F (tri u w y) I K y w b d) : v ∉ d := by
  intro hv
  have hbase : s(b,y) ∈ fixedEdges I := by rw [Sym2.eq_swap]; exact A.base
  obtain ⟨hbv,hbn⟩ := h.feasible.tip_spoke A.source hbase A.closing hv
  have hbv' := support_subset_occupied (mem_filter.mp A.source).1 hbv
  have hvw : G.Adj v w := triangle_subset_edges G hw (by simp [tri] : s(v,w) ∈ _)
  have hwb : G.Adj w b := triangle_subset_edges G A.contact (by simp [tri] : s(w,b) ∈ _)
  have ht := triangle_mem G hvw hwb (show G.Adj b v from h.feasible.support_edge
    (mem_filter.mp A.source).1 hbv)
  have hh : tri v w b ∩ occupied F = {s(b,v)} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨by simp [tri],hbv'⟩,?_⟩
    intro e he
    obtain ⟨he,heo⟩ := mem_inter.mp he
    simp only [tri,mem_insert,mem_singleton] at he
    have hr := A.red
    grind only
  obtain ⟨p,q,hpq,_,heq⟩ := h.only_base (triangles_triple G) ht hh
  exact hbn (mem_biUnion.mpr ⟨_,hpq,by rw [fixed_pair,heq]; simp⟩)

end IsOptimal
end Tuza

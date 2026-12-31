import Tuza.Meets
import Tuza.Transit
import Tuza.ConflictEdges

/-! # Distinct red classes at one demand (Lemma 4.1, part 1)

The edge between the two tips of a common block could be an input.
The two-book exchange needs only that this edge be outside the ordinary
support. In fact the same proof works whenever the third edges are
tagged, regardless of which block edges are marked red.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f g r s d a k l : Sym2 V} {S T U : Finset (Sym2 V)}

theorem Calls.blue (hf : C.Calls f d) (h : IsFeasible (triangles G) F) : f ∈ C.blue := by
  obtain ⟨i,hi,hfi,_⟩ := hf
  have hiO := (mem_filter.mp (C.ordinary hi)).1
  have hfs := fixed_subset _ hfi
  refine mem_sdiff.mpr ⟨support_subset_occupied hiO hfs,?_⟩
  intro hc
  obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hc
  obtain ⟨hjO,hn⟩ := mem_sdiff.mp hj
  have hjF := (mem_sdiff.mp (mem_filter.mp hjO).1).1
  exact hn (h.owner (mem_sdiff.mp hiO).1 hjF hfs (fixed_subset _ hfj) ▸ hi)

/-- Two released bases of a triangle force its third edge into the ordinary support. -/
theorem Calls.third (hf : C.Calls f d) (hg : C.Calls g a)
    (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G) (he : T = {f,g,r}) :
    r ∈ occupied (F \ C.B) := by
  have hf' := hf.blue h.feasible
  have hg' := hg.blue h.feasible
  obtain ⟨i,hi,hfi,_⟩ := hf
  obtain ⟨j,hj,hgj,_⟩ := hg
  by_contra hn
  refine C.no_two_books h ht he hn hf' hg' (C.ordinary hi) (C.ordinary hj) ?_
    (fixed_subset _ hfi) (fixed_subset _ hgj)
  rintro rfl
  obtain ⟨hiO,hic⟩ := mem_filter.mp (C.ordinary hi)
  have hc := (h.feasible.valid _ (mem_sdiff.mp hiO).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hic] at hc
  have hfg := card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hfi _ hgj
  have h3 := triangles_triple G T ht
  rw [he,hfg,insert_idem] at h3
  have h2 : ({g,r} : Finset (Sym2 V)).card ≤ 2 := card_le_two
  omega

variable (C)

/-- Even a block input can be used as the third edge in the class
comparison. Only the two tag witnesses are needed. -/
theorem same_edge_keys (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hne : T ≠ U)
    (ht' : T = {e,f,r}) (hu' : U = {e,g,s}) (hf : C.Calls f d) (hg : C.Calls g a)
    (hr : C.Tag r k) (hs' : C.Tag s l) : k ≠ l := by
  rintro rfl
  obtain ⟨x,y,u,rfl,rfl,rfl,rfl⟩ := named_contact ht ht'
  obtain ⟨z,w,v,heq,rfl,rfl,rfl⟩ := named_contact hu hu'
  have hxy := (tri_distinct ht).1
  have hyu := (tri_distinct ht).2.1
  have hux := (tri_distinct ht).2.2
  have hvw := (tri_distinct hu).2.1.symm
  have hvz := (tri_distinct hu).2.2
  rw [Sym2.eq_iff] at heq
  have hred : s(y,u) ≠ s(w,v) := by
    rw [ne_eq,Sym2.eq_iff]
    grind only
  obtain ⟨i,hi,hri,hsi⟩ := (C.equal_keys hr hs').resolve_left hred
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hvi := h.feasible.valid _ hiF
  have hc := (C.closes _ hi).1
  have hdis := C.block_disjoint_ordinary h.feasible hi
  rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have huv : u ≠ v := fun he => hne (by rw [he])
    have hui := block_endpoint hc hri (by simp : u ∈ _)
    have hvi' := block_endpoint hc hsi (by simp : v ∈ _)
    have huv' := hvi.block_pair hic hc hui hvi' huv
    have hxu : G.Adj x u := triangle_subset_edges G ht (tip_edge x y u)
    have hxv : G.Adj x v := triangle_subset_edges G hu (tip_edge x y v)
    have hnew := triangle_mem G hxu (hvi.block_edge hc huv') hxv.symm
    exact disjoint_left.mp hdis (hf.third hg h hnew (book_sides x u v)) huv'
  · have hxi := block_endpoint hc hsi (by simp : x ∈ _)
    have hyi := block_endpoint hc hri (by simp : y ∈ _)
    exact disjoint_left.mp hdis (IsFeasible.single_sub (C.single_ordinary hs) he)
      (hvi.block_pair hic hc hxi hyi hxy)

/-- The base contacts at a fixed single edge have distinct red classes. -/
theorem same_edge_class (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (ht : T ∈ triangles G) (hu : U ∈ triangles G) (hne : T ≠ U)
    (ht' : T = {e,f,r}) (hu' : U = {e,g,s}) (hf : C.Calls f d) (hg : C.Calls g a)
    (_hr : C.Red r) (_hs : C.Red s) (hr : C.Tag r k) (hs' : C.Tag s l) : k ≠ l :=
  C.same_edge_keys h hs he ht hu hne ht' hu' hf hg hr hs'

end Tuza.ColorPlan

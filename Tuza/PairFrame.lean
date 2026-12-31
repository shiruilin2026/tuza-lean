import Tuza.Terminal
import Tuza.ExposedCases
import Tuza.Outside

/-!
# Two omitted edges and an ordinary spoke (§5)

The singles abx and acy give the path of demands bx, ax, ay, cy.
The only possible internal loose edges are cx, by, and the chord xy.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V} {e r k : Sym2 V}

structure PairFrame (C : ColorPlan G F) (E : Finset (Sym2 V)) (a b c x y : V) : Prop where
  abc : tri a b c ∈ triangles G
  abx : {tri a b x} ∈ F
  acy : {tri a c y} ∈ F
  ab : s(a, b) ∈ E
  ac : s(a, c) ∈ E
  bc : C.OrdinarySpoke s(b, c)
  nodup : [a, b, c, x, y].Nodup

/-- There is no loose cross pair and no chord. An absent graph edge
does not count as loose. -/
def PairClear (C : ColorPlan G F) (b c x y : V) : Prop :=
  ∀ r ∈ ({s(c, x),s(b, y),s(x, y)} : Finset (Sym2 V)), r ∈ G.edgeSet → ∀ k, ¬ C.Tag r k

theorem OmittedSet.pair_frame (L : C.OmittedSet E) (h : IsFeasible (triangles G) F)
    (one : ∀ S, {S} ∈ F → (S ∩ E).card ≤ 1) (ht : tri a b c ∈ triangles G)
    (hab : s(a, b) ∈ E) (hac : s(a, c) ∈ E) (hbc : C.OrdinarySpoke s(b, c)) :
    ∃ x y, C.PairFrame E a b c x y := by
  obtain ⟨x,hx⟩ := L.single_through h hab
  obtain ⟨y,hy⟩ := L.single_through h hac
  refine ⟨x,y,ht,hx,hy,hab,hac,hbc,?_⟩
  obtain ⟨hab',hbc',hca'⟩ := tri_distinct ht
  obtain ⟨_,hbx,hxa⟩ := tri_distinct ((h.valid _ hx).subset (mem_singleton_self _))
  obtain ⟨_,hcy,hya⟩ := tri_distinct ((h.valid _ hy).subset (mem_singleton_self _))
  have dxy := separate one h hx hy (by simp [tri]) hab (by simp [tri]) hac
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
  have hxc : x ≠ c := fun hh => disjoint_left.mp dxy (tip_edge _ _ _) (by simp [hh,tri])
  have hyb : y ≠ b := fun hh => disjoint_right.mp dxy (tip_edge _ _ _) (by simp [hh,tri])
  have hxy : x ≠ y := fun hh => disjoint_left.mp dxy (tip_edge _ _ _)
    (by rw [hh]; exact tip_edge _ _ _)
  simp
  grind only

/-- An ordinary spoke is still a spoke after replacing the blocks. -/
theorem OrdinarySpoke.off_core (hs : C.OrdinarySpoke e)
    (h : IsFeasible (triangles G) H) (ho : F \ C.B ⊆ H) : e ∉ core H := by
  obtain ⟨i,hi,hei,hn⟩ := hs
  have hiO := (mem_filter.mp hi).1
  intro hc
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hc
  obtain rfl := h.owner (ho hiO) hj hei (fixed_subset _ hej)
  exact hn (mem_biUnion.mpr ⟨i,hiO,hej⟩)

namespace PairFrame
variable (M : C.PairFrame E a b c x y) (h : IsFeasible (triangles G) F)
include M

theorem single_edge (he : e ∈ tri a b x ∪ tri a c y) : e ∈ occupied (F \ C.B) :=
  (mem_union.mp he).elim (fun hm => IsFeasible.single_sub (C.single_ordinary M.abx) hm)
    (fun hm => IsFeasible.single_sub (C.single_ordinary M.acy) hm)

theorem bc_occupied : s(b, c) ∈ occupied (F \ C.B) := by
  obtain ⟨_,hi,hei,_⟩ := M.bc
  exact support_subset_occupied (mem_filter.mp hi).1 hei

omit M [Fintype V] in
theorem endpoint (he : e ∈ tri a b x ∪ tri a c y) (hu : u ∈ e) :
    u ∈ ({a,b,c,x,y} : Finset V) := by
  simp only [mem_insert,mem_singleton]
  rcases mem_union.mp he with he|he <;> have := endpoint_of_tri he hu <;> tauto

include h
theorem internal_pair (hu : u ∈ ({a,b,c,x,y} : Finset V)) (hv : v ∈ ({a,b,c,x,y} : Finset V))
    (hedge : s(u, v) ∈ G.edgeSet) (hr : C.Tag s(u, v) k) :
    s(u, v) ∈ ({s(c, x),s(b, y),s(x, y)} : Finset (Sym2 V)) := by
  have hn : s(u, v) ∉ tri a b x ∪ tri a c y := fun hm => C.tag_out h hr (M.single_edge hm)
  have hbc : s(u, v) ≠ s(b, c) := fun heq => C.tag_out h hr (heq.symm ▸ M.bc_occupied)
  have huv := (show G.Adj u v from hedge).ne
  simp only [mem_insert,mem_singleton] at hu hv
  simp only [ne_eq,mem_union,tri_edges,mem_insert,mem_singleton,Sym2.eq_iff] at hn hbc ⊢
  grind only

/-- Every nonexternal open tip uses one of the two cross pairs or the chord. -/
theorem internal_open (he : s(u, v) ∈ tri a b x ∪ tri a c y)
    (w : C.OpenTip u v t r) (ht : t ∈ ({a,b,c,x,y} : Finset V)) :
    r ∈ ({s(c, x),s(b, y),s(x, y)} : Finset (Sym2 V)) := by
  obtain ⟨k,hr⟩ := w.classed
  obtain ⟨f,_,heq⟩ := w.edge
  have hw := w.triangle
  rw [heq] at hw
  obtain ⟨p,hp,hpr⟩ := tip_end hw (w.ends heq).1 (w.ends heq).2
  subst r
  exact M.internal_pair h (endpoint he hp) ht (triangle_subset_edges G hw (by simp)) hr

theorem external_tip (hc : C.PairClear b c x y) (he : s(u, v) ∈ tri a b x ∪ tri a c y)
    (w : C.OpenTip u v t r) : t ∉ ({a,b,c,x,y} : Finset V) := by
  intro ht
  obtain ⟨k,hr⟩ := w.classed
  obtain ⟨f,_,heq⟩ := w.edge
  have hm : r ∈ tri u v t := by simp [heq]
  exact hc _ (M.internal_open h he w ht) (triangle_subset_edges G w.triangle hm) _ hr

/-- After excluding the three pairs a block can touch at most one
vertex of the frame. -/
theorem one_per_block (hc : C.PairClear b c x y) {i : PageGroup (Sym2 V)} (hi : i ∈ C.B)
    (hu : u ∈ ({a,b,c,x,y} : Finset V)) (hv : v ∈ ({a,b,c,x,y} : Finset V))
    (hui : OnGroup i u) (hvi : OnGroup i v) : u = v := by
  by_contra hne
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hval := h.valid _ hiF
  have hcl := (C.closes i hi).1
  have hm := hval.block_pair hic hcl hui hvi hne
  have hed := hval.block_edge hcl hm
  have ht : C.Tag s(u, v) (C.extra i) := .inr ⟨i,hi,rfl,hm⟩
  exact hc _ (M.internal_pair h hu hv hed ht) hed _ ht

end PairFrame
end Tuza.ColorPlan

import Tuza.Terminal

/-!
# External tips and chords in a three-omission frame (§5)

Among the six displayed vertices a loose edge can only join two
extras. This also restricts the frame vertices in any one block.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {e f r k : Sym2 V} {a b c x y z u v : V}
    {i : PageGroup (Sym2 V)}

/-- A chord must be an actual graph edge, even for exterior classes. -/
def NoChords (C : ColorPlan G F) (x y z : V) : Prop :=
  ∀ r ∈ tri x y z, r ∈ G.edgeSet → ∀ k, ¬ C.Tag r k

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsFeasible (triangles G) F)
include M

theorem single_edge (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z) :
    e ∈ occupied (F \ C.B) := by
  rcases mem_union.mp he with he|he
  · rcases mem_union.mp he with he|he
    · exact IsFeasible.single_sub (C.single_ordinary M.abx) he
    · exact IsFeasible.single_sub (C.single_ordinary M.acy) he
  exact IsFeasible.single_sub (C.single_ordinary M.bcz) he

omit M [Fintype V] in
theorem endpoint (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z) (hu : u ∈ e) :
    u ∈ [a, b, c, x, y, z] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases mem_union.mp he with he|he
  · rcases mem_union.mp he with he|he <;> have := endpoint_of_tri he hu <;> tauto
  have := endpoint_of_tri he hu
  tauto

include h

/-- Every tagged graph edge with both endpoints in the frame is a chord. -/
theorem internal_pair (hu : u ∈ [a, b, c, x, y, z]) (hv : v ∈ [a, b, c, x, y, z])
    (hedge : s(u, v) ∈ G.edgeSet) (hr : C.Tag s(u, v) k) : s(u, v) ∈ tri x y z := by
  have hn : s(u, v) ∉ tri a b x ∪ tri a c y ∪ tri b c z :=
    fun hm => C.tag_out h hr (M.single_edge hm)
  have hcx : s(u, v) ≠ s(c, x) := fun hh => M.cx (hh ▸ hedge) _ (hh ▸ hr)
  have hby : s(u, v) ≠ s(b, y) := fun hh => M.byEdge (hh ▸ hedge) _ (hh ▸ hr)
  have haz : s(u, v) ≠ s(a, z) := fun hh => M.az (hh ▸ hedge) _ (hh ▸ hr)
  have huv := (show G.Adj u v from hedge).ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  simp only [ne_eq,mem_union,tri_edges,mem_insert,mem_singleton,Sym2.eq_iff] at hn hcx hby haz ⊢
  grind only

/-- A witness with an internal tip uses a chord as its tagged edge. -/
theorem internal_chord (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k)
    (hvf : v ∈ f) (hvr : v ∈ r) (hv : v ∈ [a, b, c, x, y, z]) : r ∈ tri x y z := by
  obtain ⟨u,hu,rfl⟩ := tip_end ht hvf hvr
  exact M.internal_pair h (endpoint he hu) hv (triangle_subset_edges G ht (by simp)) hr

theorem external_tip_of_no_chords (hn : C.NoChords x y z)
    (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k)
    (hvf : v ∈ f) (hvr : v ∈ r) : v ∉ [a, b, c, x, y, z] := by
  intro hv
  exact hn _ (M.internal_chord h he ht hr hvf hvr hv) (triangle_subset_edges G ht (by simp)) _ hr

/-- The stronger, tag-only no-chord hypothesis is convenient when
all three extra pairs have already been checked. -/
theorem external_tip
    (hn : ∀ k, C.Tag s(x, y) k ∨ C.Tag s(x, z) k ∨ C.Tag s(y, z) k → False)
    (he : e ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k)
    (hvf : v ∈ f) (hvr : v ∈ r) : v ∉ [a, b, c, x, y, z] := by
  apply M.external_tip_of_no_chords h _ he ht hr hvf hvr
  intro r hm _ l htag
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact hn l (.inl htag)
  · exact hn l (.inr (.inl htag))
  · exact hn l (.inr (.inr htag))

/-- Vertex-level form for a contact at demand uv with tip t. -/
theorem external_on {t : V} (hn : C.NoChords x y z)
    (he : s(u, v) ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (ht : tri u v t ∈ triangles G) (hm : r ∈ tri u v t) (hr : C.Tag r k) :
    t ∉ [a, b, c, x, y, z] := by
  have her := triangle_subset_edges G ht hm
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hm
  intro hv
  refine hn _ ?_ her _ hr
  rcases hm with rfl|rfl|rfl
  · exact False.elim (C.tag_out h hr (M.single_edge he))
  · exact M.internal_pair h (endpoint he (by simp)) hv her hr
  · exact M.internal_pair h (endpoint he (by simp)) hv her hr

/-- Two distinct frame vertices in one block always determine a chord. -/
theorem block_chord (hi : i ∈ C.B)
    (hu : u ∈ [a, b, c, x, y, z]) (hv : v ∈ [a, b, c, x, y, z])
    (hui : OnGroup i u) (hvi : OnGroup i v) (hne : u ≠ v) :
    s(u, v) ∈ tri x y z ∧ s(u, v) ∈ G.edgeSet ∧ C.Tag s(u, v) (C.extra i) := by
  obtain ⟨hiF,hic⟩ := mem_filter.mp (C.sub hi)
  have hval := h.valid _ hiF
  have hcl := (C.closes i hi).1
  have hm := hval.block_pair hic hcl hui hvi hne
  have he := hval.block_edge hcl hm
  have ht : C.Tag s(u, v) (C.extra i) := .inr ⟨i,hi,rfl,hm⟩
  exact ⟨M.internal_pair h hu hv he ht,he,ht⟩

/-- In particular a block meeting a terminal cannot meet a second
frame vertex, whether or not chords exist. -/
theorem terminal_block (hi : i ∈ C.B) (hu : u ∈ [a, b, c]) (hv : v ∈ [a, b, c, x, y, z])
    (hui : OnGroup i u) (hvi : OnGroup i v) : u = v := by
  by_contra hn
  have hu' : u ∈ [a, b, c, x, y, z] := by simp at hu ⊢; tauto
  have hm := (M.block_chord h hi hu' hv hui hvi hn).1
  have hh := endpoint_of_tri hm (by simp : u ∈ s(u, v))
  have hd := M.nodup
  simp at hd hu
  grind only

theorem one_per_block (hn : C.NoChords x y z) (hi : i ∈ C.B)
    (hu : u ∈ [a, b, c, x, y, z]) (hv : v ∈ [a, b, c, x, y, z])
    (hui : OnGroup i u) (hvi : OnGroup i v) : u = v := by
  by_contra hne
  obtain ⟨hm,he,ht⟩ := M.block_chord h hi hu hv hui hvi hne
  exact hn _ hm he _ ht

end ThreeFrame
end Tuza.ColorPlan

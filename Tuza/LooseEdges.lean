import Tuza.ListKeys

/-! # Loose edges and tips on a single (§§4 and 5.1)

A loose edge can be exterior or any edge of a block, including an
unmarked input. A triangle on an ordinary nonbase edge cannot use
two loose edges. Consequently a repeated tip on a single has a
unique loose edge, and a tip cannot occur on all three demands.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)}
    {e f g r s k l : Sym2 V} {u v x y : V} {i j : PageGroup (Sym2 V)}
    (C : ColorPlan G F)

/-- Reorient all blocks away from the triangle. If only e is still
occupied, it has to be an ordinary book base. -/
theorem no_two_loose (h : IsOptimal (triangles G) F)
    (he : e ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (ht : {e,f,g} ∈ triangles G) (hf : C.Tag f k) (hg : C.Tag g l) : False := by
  obtain ⟨heo,hen⟩ := mem_sdiff.mp he
  have hn : C.Nonface {e,f,g} := fun i hi hs =>
    disjoint_left.mp (C.block_disjoint_ordinary h.feasible hi) heo (hs (mem_insert_self _ _))
  obtain ⟨H,ho,hsub,hback,_⟩ := C.orient_nonface h ht hn
  have hone : {e,f,g} ∩ occupied H = {e} := by
    refine eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr ⟨by simp,occupied_mono hsub heo⟩,fun d hd => ?_⟩
    obtain ⟨hd,hd'⟩ := mem_inter.mp hd
    have hm := hback _ hd hd'
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with hd|rfl|rfl
    · exact hd
    · exact False.elim (C.tag_out h.feasible hf hm)
    · exact False.elim (C.tag_out h.feasible hg hm)
  obtain ⟨p,q,hpq,hne,heq⟩ := ho.only_base (triangles_triple G) ht hone
  have hfix : e ∈ fixedEdges {p,q} := by rw [fixed_pair,heq]; simp
  obtain ⟨b,hb,heb⟩ := mem_biUnion.mp heo
  obtain rfl := ho.feasible.owner (hsub hb) hpq heb (fixed_subset _ hfix)
  exact hen (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hb,card_pair hne⟩,hfix⟩)

/-- Any edge of a single lies in the ordinary support outside the bases. -/
theorem single_nonbase (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) : e ∈ occupied (F \ C.B) \ bases (F \ C.B) := by
  refine mem_sdiff.mpr ⟨IsFeasible.single_sub (C.single_ordinary hs) he,?_⟩
  intro hm
  obtain ⟨b,hb,heb⟩ := mem_biUnion.mp hm
  obtain ⟨hb,hbc⟩ := mem_filter.mp hb
  have heq := h.owner (mem_sdiff.mp hb).1 hs (fixed_subset _ heb) (by simpa using he)
  simp [heq] at hbc

/-- The two-block case of Lemma 5.1(3), for every single edge. -/
theorem no_two_blocks (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (ht : {e,f,g} ∈ triangles G) (hi : i ∈ C.B) (hj : j ∈ C.B)
    (hf : f ∈ C.zone i) (hg : g ∈ C.zone j) : False := by
  rw [zone,ite_eq_left hi] at hf
  rw [zone,ite_eq_left hj] at hg
  exact C.no_two_loose h (C.single_nonbase h.feasible hs he) ht
    (k := C.extra i) (l := C.extra j) (.inr ⟨_,hi,rfl,hf⟩) (.inr ⟨_,hj,rfl,hg⟩)

/-- The block-and-spoke case, assuming that reserves are excluded at e. -/
theorem no_spoke_block (he : ∀ q, ¬C.LooseKey e q)
    (ht : {e,f,g} ∈ triangles G) (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hi : i ∈ C.B) (hg : g ∈ C.zone i) : False := by
  rw [zone,ite_eq_left hi] at hg
  exact he (C.extra i) ⟨f,hf,g,.inr ⟨_,hi,rfl,hg⟩,ht⟩

/-- A tip is the common vertex of the partner and the tagged edge.
The latter joins the tip to a vertex of the demand. -/
theorem tip_end (ht : {e,f,r} ∈ triangles G) (hf : v ∈ f) (hr : v ∈ r) :
    ∃ a ∈ e, r = s(a,v) := by
  obtain ⟨a,b,c,rfl,rfl,rfl,heq⟩ := named_contact ht rfl
  have hab := (tri_distinct (show tri a b c ∈ triangles G by rw [← heq]; exact ht)).1
  have hv : v = c := by
    rw [Sym2.mem_iff] at hf hr
    grind only
  exact ⟨b,by simp,by rw [hv]⟩

/-- Every tagged edge from a fixed outside vertex to a given single
uses the same endpoint on that single. -/
theorem unique_tagged_end (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hx : x ∈ e) (hy : y ∈ f)
    (hr : C.Tag s(x,v) k) (hs' : C.Tag s(y,v) l)
    (hxv : s(x,v) ∈ G.edgeSet) (hyv : s(y,v) ∈ G.edgeSet) : x = y := by
  by_contra hne
  have hu := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  have hxy := triangle_ends hu he hf hx hy hne
  have ht := triangle_mem G (triangle_subset_edges G hu hxy) hyv (show G.Adj x v from hxv).symm
  rw [book_sides] at ht
  exact C.no_two_loose h (C.single_nonbase h.feasible hs hxy) ht hr hs'

/-- Contacts sharing a tip on the same single have the same tagged edge
and the same class. This applies also to unmarked reserves. -/
theorem same_tip_tag (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hg : g ∈ S) (ht : {e,f,r} ∈ triangles G) (hu : {g,k,s} ∈ triangles G)
    {a b : Sym2 V} (hr : C.Tag r a) (hs' : C.Tag s b)
    (hvf : v ∈ f) (hvr : v ∈ r) (hvk : v ∈ k) (hvs : v ∈ s) :
    r = s ∧ a = b := by
  obtain ⟨x,hx,rfl⟩ := tip_end ht hvf hvr
  obtain ⟨y,hy,rfl⟩ := tip_end hu hvk hvs
  have hxv := triangle_subset_edges G ht (by simp : s(x,v) ∈ _)
  have hyv := triangle_subset_edges G hu (by simp : s(y,v) ∈ _)
  obtain rfl := C.unique_tagged_end h hs he hg hx hy hr hs' hxv hyv
  exact ⟨rfl,C.tag_unique h.feasible hr hs'⟩

/-- Exposed or marked edges used at a single have their contact tips
strictly outside the single. -/
theorem tip_outside (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (ht : {e,f,r} ∈ triangles G) (hr : C.Tag r k) (hvf : v ∈ f) (hvr : v ∈ r) :
    ¬ OnGroup {S} v := by
  obtain ⟨x,hx,rfl⟩ := tip_end ht hvf hvr
  have hne := (show G.Adj x v from triangle_subset_edges G ht (by simp : s(x,v) ∈ _)).ne
  rintro ⟨a,ha,hva⟩
  rw [support_singleton] at ha
  have hS := (h.valid _ hs).subset (mem_singleton_self _)
  exact C.tag_out h hr (IsFeasible.single_sub (C.single_ordinary hs)
    (triangle_ends hS he ha hx hva hne))

/-- A tagged edge at a given single determines the tip, also for block
edges that are not red in the full coloring. -/
theorem tagged_tip_unique (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hg : g ∈ S) (ht : {e,f,r} ∈ triangles G) (hu : {g,l,r} ∈ triangles G)
    (hr : C.Tag r k) (hvf : v ∈ f) (hvr : v ∈ r) (hul : u ∈ l) (hur : u ∈ r) :
    v = u := by
  have hn := C.tip_outside h hs he ht hr hvf hvr
  obtain ⟨y,hy,rfl⟩ := tip_end hu hul hur
  exact (Sym2.mem_iff.mp hvr).resolve_left fun heq =>
    hn ⟨g,by simpa using hg,heq ▸ hy⟩

/-- A tip cannot occur on all three lists, even allowing tagged inputs
as reserves. -/
theorem no_three_tips (h : IsOptimal (triangles G) F) (hs : {S} ∈ F) (v : V) :
    ¬∀ e ∈ S, ∃ f r k, C.Tag r k ∧ {e,f,r} ∈ triangles G ∧ v ∈ f ∧ v ∈ r := by
  intro hall
  have htag (e) (he : e ∈ S) : ∃ x ∈ e, ∃ k, C.Tag s(x,v) k ∧ s(x,v) ∈ G.edgeSet := by
    obtain ⟨f,r,k,hr,ht,hvf,hvr⟩ := hall e he
    obtain ⟨x,hx,rfl⟩ := tip_end ht hvf hvr
    exact ⟨x,hx,k,hr,triangle_subset_edges G ht (by simp)⟩
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  obtain ⟨e,he⟩ := (triangles_triple G).ne hS
  obtain ⟨x,hx,k,hk,hxv⟩ := htag e he
  have common (f) (hf : f ∈ S) : x ∈ f := by
    obtain ⟨y,hy,l,hl,hyv⟩ := htag f hf
    exact (C.unique_tagged_end h hs he hf hx hy hk hl hxv hyv).symm ▸ hy
  obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles G).mp hS
  have h₁ := Sym2.mem_iff.mp (common s(a,b) (by simp [tri]))
  have h₂ := Sym2.mem_iff.mp (common s(b,c) (by simp [tri]))
  have h₃ := Sym2.mem_iff.mp (common s(c,a) (by simp [tri]))
  have := hab.ne
  have := hbc.ne
  have := hca.ne
  grind only

end Tuza.ColorPlan

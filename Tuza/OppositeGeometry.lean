import Tuza.OppositeTrade

/-! # Which vertices of a single can lie in a spoke book? (§6.1) -/
namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {S : Finset (Sym2 V)} {x y z d u : V}
  {i j b : PageGroup (Sym2 V)} {e f g r t k l : Sym2 V}

/-- If a book contains two vertices of a single, they form the
missing pair. Every spoke at one has a corresponding spoke at the other. -/
theorem IsFeasible.across_single (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (he : s(x,y) ∈ S) (hb : b ∈ books F)
    (hxu : s(x,u) ∈ support b) (hy : OnGroup b y) :
    s(y,u) ∈ support b ∧ s(y,u) ∉ fixedEdges b := by
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  have hne : b ≠ {S} := by rintro rfl; simp at hc
  have hxy := (show G.Adj x y from triangle_subset_edges G
    ((h.valid _ hs).subset (mem_singleton_self S)) he).ne
  have hxu' := (show G.Adj x u from h.support_edge hb hxu).ne
  have hmiss : s(x,y) ∉ support b :=
    disjoint_right.mp (h.disjoint hb hs hne) (by simpa using he)
  have hyu : y ≠ u := fun heq => hmiss (heq.symm ▸ hxu)
  have hx : OnGroup b x := ⟨_,hxu,by simp⟩
  have hu : OnGroup b u := ⟨_,hxu,by simp⟩
  have hyx : s(y,x) ∉ support b := by rwa [Sym2.eq_swap]
  refine ⟨((h.valid _ hb).missing_pair hc hy hx hu hxy.symm hyu hxu').resolve_left hyx,?_⟩
  intro hf
  obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hxu
  have hyp := (mem_fixed_iff.mp hf).2 _ hp
  exact hmiss (subset_support hp (triangle_ends ((h.valid _ hb).subset hp)
    (show s(x,u) ∈ p from hxp) hyp (by simp) (by simp) hxy))

namespace ColorPlan
variable {C : ColorPlan G F}

/-- The book supplying the choice spoke at x cannot contain y. -/
theorem OrdinaryChoice.misses (R : C.OrdinaryChoice x y d i j)
    (h : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : s(x,y) ∈ S) :
    ¬OnGroup i y := by
  intro hy
  have hf := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hyi := (hf.across_single (C.single_ordinary hs) he R.left R.first hy).1
  exact R.diff (hf.owner (mem_filter.mp R.left).1 (mem_filter.mp R.right).1 hyi R.second)

variable (C)

/-- On a tagged contact the endpoint opposite its partner lies outside
the book. This applies equally to a marked or unmarked block edge. -/
theorem spoke_position (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (he : s(x,z) ∈ S) (ht : {s(x,z),f,r} ∈ triangles G)
    (hr : C.Tag r k) (hb : b ∈ books (F \ C.B)) (hf : f ∈ support b) :
    (x ∈ f ∧ ¬OnGroup b z) ∨ (z ∈ f ∧ ¬OnGroup b x) := by
  have hf' := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  obtain ⟨a,c,u,hac,rfl,rfl,_⟩ := named_contact ht rfl
  have hax : s(a,c) ∈ S := hac ▸ he
  have hn : ¬ OnGroup b c := fun hc => C.tag_out h hr
    (support_subset_occupied (mem_filter.mp hb).1
      (hf'.across_single (C.single_ordinary hs) hax hb hf hc).1)
  rw [Sym2.eq_iff] at hac
  rcases hac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨by simp,hn⟩
  · exact .inr ⟨by simp,hn⟩

/-- A book supplying both spoke witnesses cannot supply the
ordinary choice at x. Swapping x and y gives the other exclusion. -/
theorem common_book_ne_choice (h : IsFeasible (triangles G) F)
    (hs : {tri x y z} ∈ F) (R : C.OrdinaryChoice x y d i j)
    (ht : {s(x,z),f,r} ∈ triangles G) (hu : {s(y,z),g,t} ∈ triangles G)
    (hr : C.Tag r k) (hf : f ∈ support b) (hg : g ∈ support b) : b ≠ i := by
  rintro rfl
  have hy := R.misses h hs (by simp [tri])
  have hx : OnGroup b x := ⟨_,R.first,by simp⟩
  have hz := (C.spoke_position h hs (tip_edge _ _ _) ht hr R.left hf).resolve_right
    (fun hh => hh.2 hx)
  obtain ⟨u,hu',hug⟩ := common_vertex_in_triangle hu
    (by simp : s(y,z) ∈ _) (by simp : g ∈ _)
  have hm : OnGroup b u := ⟨_,hg,hug⟩
  exact (Sym2.mem_iff.mp hu').elim (fun heq => hy (heq ▸ hm)) (fun heq => hz.2 (heq ▸ hm))

/-- A witness through z in the right choice book produces a loose
witness on the unused edge, in precisely the same class. -/
theorem right_book_spoke (h : IsFeasible (triangles G) F)
    (hs : {tri x y z} ∈ F) (R : C.OrdinaryChoice x y d i j)
    (ht : {s(x,z),f,r} ∈ triangles G) (hr : C.Tag r k) (hf : f ∈ support j) :
    ∃ g, C.OrdinarySpoke g ∧ ∃ t, C.Tag t k ∧ {s(x,y),g,t} ∈ triangles G := by
  have hs' : {tri y x z} ∈ F := by rwa [tri_swap]
  have hx := R.swap.misses h hs' (by simp [tri])
  obtain ⟨a,c,u,hac,rfl,rfl,_⟩ := named_contact ht rfl
  rw [Sym2.eq_iff] at hac
  rcases hac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact False.elim (hx ⟨_,hf,by simp⟩)
  have hf' := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hy : OnGroup j y := ⟨_,R.second,by simp⟩
  obtain ⟨hyu,hyn⟩ := hf'.across_single (C.single_ordinary hs)
    (show s(z,y) ∈ _ by rw [Sym2.eq_swap]; simp [tri]) R.right hf hy
  have hj := (mem_filter.mp R.right).1
  have hS := (h.valid _ hs).subset (mem_singleton_self _)
  have hxy : G.Adj x y := triangle_subset_edges G hS (by simp [tri] : s(x,y) ∈ _)
  have hxu : G.Adj x u := triangle_subset_edges G ht (by simp : s(x,u) ∈ _)
  have hty := triangle_mem G hxy (show G.Adj y u from hf'.support_edge hj hyu) hxu.symm
  refine ⟨s(y,u),⟨_,R.right,hyu,?_⟩,s(x,u),hr,?_⟩
  · intro he
    obtain ⟨b,hb,heb⟩ := mem_biUnion.mp he
    obtain rfl := hf'.owner hb hj (fixed_subset _ heb) hyu
    exact hyn heb
  · rw [book_sides,pair_comm s(x,u) s(y,u)] at hty
    exact hty

end ColorPlan
end Tuza

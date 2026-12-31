import Tuza.LongObligation
import Tuza.RegularTips

/-! # At the opposite page only one of the two spokes is available (§13.4) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U R : Finset (Sym2 V)} {f g w r a b k m t : Sym2 V} {P : PageGroup (Sym2 V)}
    {z p d e y : V}

theorem CommonContact.opposite_missing (W : C.CommonContact S T s(z,y) b k)
    (h : IsOptimal (triangles G) F) (L : C.Regular T m R)
    (hp : P ∈ books (F \ C.B)) (hshape : P = {tri z p d,tri z p e})
    (he : C.OrdinarySpoke s(z,e)) (hy : s(y,e) ∉ extended G F) : s(p,e) ∉ R.erase m := by
  have hZ : s(z,p) ∈ support P := by rw [hshape]; simp [tri]
  have hz : s(z,e) ∈ support P := by rw [hshape]; simp [tri]
  obtain ⟨hp,hpc⟩ := mem_filter.mp hp
  have hP := (mem_sdiff.mp hp).1
  have hneq : P ≠ {T} := by rintro rfl; simp at hpc
  have hzP : s(z,p) ∉ T := fun hh => disjoint_left.mp
    (h.feasible.disjoint hP W.second hneq) hZ (by simpa using hh)
  have hzE := he.off_single W.second
  have hzp := (show G.Adj z p from h.feasible.support_edge hP hZ).ne
  have hze := (he.adj h.feasible).ne
  have hT := (h.feasible.valid _ W.second).subset (mem_singleton_self _)
  intro hm
  have hcase := L.spoke_ends hm
  obtain ⟨u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := W.split
  · rcases hcase with ⟨hpm,_⟩|⟨hem,_⟩
    · exact hzP (triangle_ends hT W.right L.unused (by simp) hpm hzp)
    exact hzE (triangle_ends hT W.right L.unused (by simp) hem hze)
  have hzu : G.Adj z u := triangle_subset_edges G W.triad (by simp : s(z,u) ∈ _)
  have hup : u ≠ p := fun hh => C.red_out h.feasible W.red
    (support_subset_occupied hp (hh.symm ▸ hZ))
  have hue : u ≠ e := fun hh => C.red_out h.feasible W.red
    (support_subset_occupied hp (hh.symm ▸ hz))
  rcases L.endpoint h.feasible W.right with hym|hum
  · rcases hcase with ⟨_,hall⟩|⟨hem,_⟩
    · exact (hall y hym).rev.not_red h.feasible (.inl hy)
    have hye : y ≠ e := by
      intro hh
      exact he.off_single W.first (hh ▸ W.left)
    exact hy (mem_union_left _ (IsFeasible.single_sub W.second
      (triangle_ends hT L.unused L.unused hym hem hye)))
  rcases hcase with ⟨_,hall⟩|⟨hem,_⟩
  · exact he.no_red_pair h (hall u hum).rev hzu W.red
  have hme := (Sym2.mem_and_mem_iff hue.symm).mp (And.intro hem hum)
  exact L.no_contact h.feasible hme he.rev.nonbase (he.adj h.feasible).symm
    hzu.symm (by rw [eq_swap]; exact W.red)

namespace ShortSpoke
variable (A : C.ShortSpoke S f g w r P) (h : IsOptimal (triangles G) F)
include A h

theorem other_capacity (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t)
    (W : C.CommonContact S T f b k) (L : C.Regular T m R) {c}
    (hc : c ∈ R.erase m) (hh : c ∈ C.conflictSet w) : c = w ∨ c = a := by
  obtain ⟨_,z,hzf,hzw,hza⟩ := A.common_vertex h ht ha hout hne
  obtain ⟨y,rfl⟩ := mk_from_mem hzf
  obtain ⟨d,rfl⟩ := mk_from_mem hzw
  obtain ⟨e,rfl⟩ := mk_from_mem hza
  have hye : y ≠ e := fun hh => ha.off_single A.single (hh ▸ A.first)
  have heq : t = s(y,e) := by
    obtain ⟨u,v,s',hf,ha',ht',htri⟩ := named_contact ht rfl
    have hnd := tri_distinct (show tri u v s' ∈ triangles G by rw [← htri]; exact ht)
    rw [Sym2.eq_iff] at hf ha'
    rw [ht',Sym2.eq_iff]
    grind only
  subst t
  obtain ⟨haP,i,hi,hwi,_,hall⟩ := A.opposite h ht ha hout hne
  obtain ⟨hP,hcP⟩ := mem_filter.mp A.book
  have hO : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
  obtain rfl := hO.owner hP hi A.spoke hwi
  obtain ⟨p,hshape⟩ := (hO.valid P hP).opposed_tips hcP
    (fun h' => A.off (mem_biUnion.mpr ⟨P,hP,h'⟩))
    (fun h' => ha.off_ordinary_core (mem_biUnion.mpr ⟨P,hP,h'⟩)) hall
  have hno := W.opposite_missing h L A.book hshape ha hout
  rcases mem_conflictSet.mp hh with hh|⟨hn,i,hi,hwi,_,hall'⟩
  · exact .inl hh
  obtain rfl := hO.owner hP hi A.spoke hwi
  obtain ⟨U,hU,hmiss⟩ := hO.avoid_noncore A.off _ hP
  have hU' : U = tri z p e := by
    rw [hshape,mem_insert,mem_singleton] at hU
    exact hU.resolve_left (fun hh => disjoint_singleton_left.mp hmiss (by rw [hh]; simp [tri]))
  have hcu := (hall' U hU).resolve_left (disjoint_singleton_left.mp hmiss)
  have hbase : s(z,p) ∈ core (F \ C.B) := by
    refine mem_biUnion.mpr ⟨_,hP,?_⟩
    rw [hshape,fixed_pair]; simp [tri]
  rw [hU',book_sides,mem_insert,mem_insert,mem_singleton] at hcu
  exact .inr ((hcu.resolve_left (ne_of_mem_of_not_mem hbase hn).symm).resolve_right
    fun heq => hno (heq ▸ hc))

end ShortSpoke
end Tuza.ColorPlan

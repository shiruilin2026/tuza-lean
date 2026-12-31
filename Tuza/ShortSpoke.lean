import Tuza.Giant
import Tuza.RegularTypes

/-! # The basic page at a short spoke (Lemma 9.3)

Only the unique basic short contact and its spoke are needed locally.
There is no assumption about added contacts.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U : Finset (Sym2 V)}
    {f g w r a t : Sym2 V} {P : PageGroup (Sym2 V)}

structure ShortSpoke (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g w r : Sym2 V)
    (P : PageGroup (Sym2 V)) : Prop where
  single : {S} ∈ F
  first : f ∈ S
  second : g ∈ S
  diff : f ≠ g
  book : P ∈ books (F \ C.B)
  spoke : w ∈ support P
  off : w ∉ core (F \ C.B)
  outer : r ∉ extended G F
  triangle : {g,w,r} ∈ triangles G
  unique : ∀ k, C.BasicKey g k → k = r

/-- An obligation is a basic spoke or a basic contact sharing the
short contact's red edge. -/
def Obligation (C : ColorPlan G F) (f r : Sym2 V) (T : Finset (Sym2 V)) : Prop :=
  C.BasicSpoke f T ∨ (T ∈ C.basicTriangles f ∧ r ∈ T)

namespace ShortSpoke
variable (A : C.ShortSpoke S f g w r P) (h : IsOptimal (triangles G) F)

theorem of_lengths (hs : {S} ∈ F) (hf : f ∈ S) (hg : g ∈ S)
    (hl : 2 ≤ (C.basicTriangles f).card) (hu : (C.basicTriangles g).card = 1)
    (ht : C.BasicSpoke g T) :
    ∃ w r P, C.ShortSpoke S f g w r P ∧ T = {g,w,r} := by
  obtain ⟨ht,w,r,⟨P,hP,hw,ho⟩,hr,rfl⟩ := ht
  have hne : f ≠ g := by rintro rfl; omega
  have hw' : C.OrdinarySpoke w := ⟨P,hP,hw,ho⟩
  refine ⟨w,r,P,⟨hs,hf,hg,hne,hP,hw,ho,hr,ht,?_⟩,rfl⟩
  intro k hk
  rw [← C.card_basicKeys hs hg] at hu
  exact card_le_one.mp hu.le _ (C.mem_basicKeys.mpr hk) _
    (C.mem_basicKeys.mpr ⟨hr,w,hw'.nonbase,ht⟩)

include A
theorem ordinary : C.OrdinarySpoke w := ⟨_,A.book,A.spoke,A.off⟩
theorem tag : C.Tag r r := .inl ⟨A.outer,rfl⟩

include h
theorem opposite (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t) :
    a ∈ support P ∧ Tuza.Opposed (F \ C.B) w a := by
  obtain ⟨H,ho,hsub,hr,ht',hdis,_⟩ := C.expose_opposite h A.single A.second A.first
    A.diff.symm A.triangle ht A.ordinary.nonbase ha.nonbase A.tag (l := t) (.inl ⟨hout,rfl⟩) hne
  have hp := (mem_filter.mp A.book).1
  have haP := ho.same_spoke_book (triangles_triple G) (hsub (C.single_ordinary A.single))
    A.second A.first A.triangle ht hdis hr ht' (A.ordinary.off_core ho.feasible hsub)
    (ha.off_core ho.feasible hsub) (hsub hp) A.spoke
  refine ⟨haP,P,hp,A.spoke,haP,?_⟩
  intro p hpp
  by_contra! hn
  have hav : Avoidable H {w,a} := by
    intro j hj
    by_cases hjp : j = P
    · subst j
      exact ⟨p,hpp,by simp [hn.1,hn.2]⟩
    obtain ⟨q,hq⟩ := (ho.feasible.valid _ hj).nonempty
    have hd := ho.feasible.disjoint hj (hsub hp) hjp
    exact ⟨q,hq,disjoint_left.mpr fun e he hq' => disjoint_left.mp hd (subset_support hq hq')
      (by rcases mem_insert.mp he with rfl|he
          · exact A.spoke
          · exact (mem_singleton.mp he).symm ▸ haP)⟩
  refine ho.opposite_trade (triangles_triple G) (hsub (C.single_ordinary A.single))
    A.triangle ht hdis (empty_packing _) (by simp) (by simp) ?_
    (lt_of_le_of_lt card_le_two (by simp)) hav
  intro e he heo
  have hg := A.second
  have hf := A.first
  simp only [mem_union,mem_insert,mem_singleton] at he ⊢
  grind only

/-- The long contact's red edge avoids both endpoints of the short demand. -/
theorem red_misses (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t) : Apart t g := by
  have haP := (A.opposite h ht ha hout hne).1
  obtain ⟨b,c,v,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  intro p hp hpg
  have hvc : v ∉ g := fun hm => C.tip_outside h.feasible A.single A.first ht
    (k := s(c, v)) (.inl ⟨hout,rfl⟩) (by simp : v ∈ s(b, v)) (by simp)
    ⟨_,by simpa using A.second,hm⟩
  obtain rfl := (Sym2.mem_iff.mp hp).resolve_right fun hh => hvc (hh ▸ hpg)
  obtain ⟨z,hzg,hzw⟩ := common_vertex_in_triangle A.triangle
    (by simp : g ∈ _) (by simp : w ∈ _)
  have hbz : b ≠ z := by
    rintro rfl
    have hbp := (show G.Adj b p from triangle_subset_edges G ht (by simp : s(b, p) ∈ _)).ne
    exact A.diff (Sym2.eq_of_ne_mem hbp (by simp) (by simp) hzg hpg)
  obtain ⟨hpz,_,hsp,hu⟩ := across_basic h.feasible A.single A.book A.first haP
    (triangle_subset_edges G ht (by simp)) hout ⟨_,by simpa using A.second,hzg⟩
    ⟨_,A.spoke,hzw⟩ hbz
  have hg : g = s(p, z) := Sym2.eq_of_ne_mem hpz hpg hzg (by simp) (by simp)
  rw [← hg] at hu
  exact hne (A.unique _ ⟨hout,_,hsp.nonbase,hu⟩).symm

/-- When a second exterior red occurs, the two spokes run through
the same vertex of the single, and the first red misses the long edge. -/
theorem common_vertex (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t) :
    Apart r f ∧ ∃ p ∈ f, p ∈ w ∧ p ∈ a := by
  have hmiss := A.red_misses h ht ha hout hne
  have haP := (A.opposite h ht ha hout hne).1
  obtain ⟨p,hpf,hpg⟩ := common_vertex_in_triangle
    ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.first A.second
  obtain ⟨b,c,v,hf,ha',ht',_⟩ := named_contact ht rfl
  have hpb : p = b := (Sym2.mem_iff.mp (hf ▸ hpf)).resolve_right
    (fun hh => hmiss p (by rw [ht']; simp [hh]) hpg)
  have hpa : p ∈ a := by rw [ha',hpb]; simp
  obtain ⟨x,y,u,hg,hw,hr,hform⟩ := named_contact A.triangle rfl
  have htgu : {s(x, y),s(x, u),s(y, u)} ∈ triangles G := by
    rw [← hg,← hw,← hr]; exact A.triangle
  have hxy : s(x, y) ∈ S := hg ▸ A.second
  have hxu : s(x, u) ∈ support P := hw ▸ A.spoke
  have hyu : s(y, u) ∉ extended G F := hr ▸ A.outer
  have hpx : p = x := by
    by_contra hn
    have hpy := (Sym2.mem_iff.mp (hg ▸ hpg)).resolve_left hn
    exact (across_basic h.feasible A.single A.book hxy hxu
      (triangle_subset_edges G htgu (by simp)) hyu ⟨_,by simpa using A.first,hpf⟩
      ⟨_,haP,hpa⟩ (Ne.symm hn)).1 hpy.symm
  refine ⟨?_,p,hpf,by rw [hw,hpx]; simp,hpa⟩
  intro q hq hqf
  have hun : u ∉ f := fun hu => C.tip_outside h.feasible A.single A.second A.triangle A.tag
    (by rw [hw]; simp : u ∈ w) (by rw [hr]; simp) ⟨_,by simpa using A.first,hu⟩
  have hqy : q = y := (Sym2.mem_iff.mp (show q ∈ s(y, u) from hr ▸ hq)).resolve_right
    (fun hh => hun (hh ▸ hqf))
  have hne' := (tri_distinct (show tri x y u ∈ triangles G by rw [← hform]; exact A.triangle)).1
  exact A.diff (Sym2.eq_of_ne_mem hne' (hpx ▸ hpf) (hqy ▸ hqf) (by simp [hg]) (by simp [hg]))

end ShortSpoke
end Tuza.ColorPlan

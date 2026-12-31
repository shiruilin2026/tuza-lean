import Tuza.RegularTips

/-! # The forced page through a basic spoke -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z a u v d t b : V} {i j p : PageGroup (Sym2 V)}
    {S T R : Finset (Sym2 V)} {m r w k e f : Sym2 V}

/-- Oriented book, with first spoke ax and other page abt. -/
structure Pages (C : ColorPlan G F) (a b x t : V) : Prop where
  mem : pairBook a b x t ∈ books (F \ C.B)

theorem spoke_pages (h : IsFeasible (triangles G) F)
    (hi : i ∈ books (F \ C.B)) (he : s(x,d) ∈ support i) (hn : s(x,d) ∉ core (F \ C.B)) :
    ∃ b t, i = pairBook x b d t ∨ i = pairBook d b x t := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have hv := h.valid _ (mem_sdiff.mp hi).1
  have hnf : s(x,d) ∉ fixedEdges i := fun hh => hn (mem_biUnion.mpr ⟨_,hi,hh⟩)
  obtain ⟨a,b,u,v,rfl,_,hfix⟩ := hv.shape hc
  rw [fixed_pair,hfix,mem_singleton] at hnf
  rw [support_pair,mem_union] at he
  have aux {u v} (h₁ : s(x,d) ∈ tri a b u)  :
      ∃ b' t, pairBook a b u v = pairBook x b' d t ∨ pairBook a b u v = pairBook d b' x t := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at h₁
    rcases h₁.resolve_left hnf with hh|hh <;>
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨b,_,.inl rfl⟩
    · exact ⟨b,_,.inr rfl⟩
    · exact ⟨a,v,.inl (by unfold pairBook; rw [tri_swap a x,tri_swap a x])⟩
    exact ⟨a,v,.inr (by unfold pairBook; rw [tri_swap a d,tri_swap a d])⟩
  rcases he with hh|hh
  · exact aux hh
  rw [pair_comm]
  exact aux hh

namespace Pages
variable (P : C.Pages a b x t) (h : IsFeasible (triangles G) F)
include P

theorem flip : C.Pages b a x t :=
  ⟨by simpa only [pairBook,tri_swap a b] using P.mem⟩

theorem reverse : C.Pages a b t x :=
  ⟨by simpa only [pairBook,pair_comm (tri a b x) (tri a b t)] using P.mem⟩

include h

theorem distinct : a ≠ b ∧ a ≠ x ∧ a ≠ t ∧ b ≠ x ∧ b ≠ t ∧ x ≠ t :=
  corners (h.mono sdiff_subset) P.mem

theorem spoke : C.OrdinarySpoke s(a,x) := by
  have hi := (mem_filter.mp P.mem).1
  have hm : s(a,x) ∈ support (pairBook a b x t) := by simp [pairBook,book_sides]
  refine ⟨_,P.mem,hm,?_⟩
  intro hc
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp hc
  obtain rfl := (h.mono sdiff_subset).owner hj hi (fixed_subset _ hej) hm
  have hh := (mem_fixed_iff.mp hej).2 (tri a b t) (by simp [pairBook])
  have hn := P.distinct h
  have hh' := endpoint_of_tri hh (by simp : x ∈ s(a,x))
  grind only

omit h in
theorem base : s(a,b) ∈ core (F \ C.B) :=
  mem_biUnion.mpr ⟨_,(mem_filter.mp P.mem).1,by simp [pairBook,tri]⟩

theorem base_not_single (hs : {S} ∈ F) : s(a,b) ∉ S := by
  intro hm
  obtain ⟨hi,hc⟩ := mem_filter.mp P.mem
  have heq := h.owner (mem_sdiff.mp hi).1 hs
    (by simp [pairBook,tri] : s(a,b) ∈ support (pairBook a b x t)) (by simpa using hm)
  rw [heq,card_singleton] at hc
  contradiction

omit h in
theorem on_opposite (he : e ∈ tri a b t) (hn : e ∉ core (F \ C.B)) :
    e = s(a,t) ∨ e = s(b,t) := by
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  exact he.resolve_left fun heq => hn (heq.symm ▸ P.base)

theorem opposite (ho : Tuza.Opposed (F \ C.B) s(a,x) f)
    (hn : f ∉ core (F \ C.B)) : f = s(a,t) ∨ f = s(b,t) := by
  obtain ⟨i,hi,he,_,hall⟩ := ho
  have hax : s(a,x) ∈ support (pairBook a b x t) := by simp [pairBook,book_sides]
  obtain rfl := (h.mono sdiff_subset).owner hi (mem_filter.mp P.mem).1 he hax
  have hx : s(a,x) ∉ tri a b t := by
    intro hm
    have hh := endpoint_of_tri hm (by simp : x ∈ s(a,x))
    have hd := P.distinct h
    grind only
  exact P.on_opposite ((hall (tri a b t) (by simp [pairBook])).resolve_left hx) hn

end Pages

namespace CommonContact
variable (A : C.CommonContact (tri x y z) T s(y,z) w r)
    (h : IsOptimal (triangles G) F) (L : C.BookRows x y z d i j)
    (B : C.SpokeAt x z u) (he : s(z,u) ∉ extended G F)
    (M : C.Regular T m R) (hn : s(y,u) ∉ T)
include A h B he M hn

theorem outside_choice : x ∉ m ∧ u ∉ m := by
  obtain ⟨p,hp,hsp,hnc⟩ := B.spoke
  obtain ⟨_,hr⟩ := C.tag_of_red A.red
  exact (show C.Neighbor x y z u p T m R w r _ from
    ⟨A.first,M,A.ne,B.triangle,he,hp,hsp,hnc,A.right,A.triad,hr,hn⟩).outside h.feasible M.unused

theorem force_opposite {p : PageGroup (Sym2 V)}
    (hp : p ∈ books (F \ C.B)) (hsp : s(x,u) ∈ support p) :
    ∃ f ∈ R.erase m, Tuza.Opposed (F \ C.B) s(x,u) f := by
  obtain ⟨_,_,_,hnc⟩ := B.spoke
  obtain ⟨f,hf,hfp,_,hall⟩ := (C.dominate_full h A.first M A.ne B.triangle he hp hsp
    hnc A.right A.triad A.red).resolve_left hn
  exact ⟨f,hf,_,(mem_filter.mp hp).1,hsp,hfp,fun q hq => (hall q hq).symm⟩

include L
theorem no_x_spoke : s(x,t) ∉ R.erase m := by
  intro ht
  obtain ⟨_,hall⟩ := (M.spoke_ends ht).resolve_left
    (fun hh => (A.outside_choice h B he M hn).1 hh.1)
  exact A.no_x_tip h L B he M hn hall

/-- With x on the base, only the opposite spoke disjoint from xu is possible. -/
theorem force_first (P : C.Pages x b u t) : s(b,t) ∈ R.erase m := by
  obtain ⟨f,hf,ho⟩ := A.force_opposite h B he M hn P.mem (by simp [pairBook,book_sides])
  obtain ⟨_,_,_,hnc⟩ := M.spoke hf
  rcases P.opposite h.feasible ho hnc with rfl|rfl
  · exact (A.no_x_spoke h L B he M hn hf).elim
  exact hf

omit L in
/-- With u on the base there is also the unused edge yt. -/
theorem force_second (P : C.Pages u b x t) (D : C.SpokeAt y z u)
    (hop : ¬ ∃ q ∈ books (F \ C.B), s(x,y) ∈ closings G q) :
    s(b,t) ∈ R.erase m ∨ m = s(y,t) := by
  obtain ⟨f,hf,ho⟩ := A.force_opposite h B he M hn P.mem (by simp [pairBook,tri])
  obtain ⟨_,_,_,hnc⟩ := M.spoke hf
  rw [eq_swap (a := x) (b := u)] at ho
  rcases P.opposite h.feasible ho hnc with rfl|rfl
  · obtain ⟨ht,hall⟩ := (M.spoke_ends hf).resolve_left
      (fun hh => (A.outside_choice h B he M hn).2 hh.1)
    have hy := A.d_tip h D he M hall
    have hyt : y ≠ t := by
      intro hyt
      subst t
      have hP := h.feasible.valid _ (mem_sdiff.mp (mem_filter.mp P.mem).1).1
      have hS := (h.feasible.valid _ A.first).subset (mem_singleton_self _)
      exact hop ⟨_,P.mem,pair_closing_mem (hP.subset (by simp [pairBook]))
        (hP.subset (by simp [pairBook])) (triangle_subset_edges G hS (by simp [tri]))⟩
    exact .inr (Sym2.eq_of_ne_mem hyt hy ht (by simp) (by simp))
  exact .inl hf

end CommonContact
end Tuza.ColorPlan

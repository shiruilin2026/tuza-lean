import Tuza.GuardEnds

/-! # A source through w cannot have either tip on the regular single (§6.4) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {R : Finset (Sym2 V)} {I : PageGroup (Sym2 V)}
  {u v x w y b : V} {m k d : Sym2 V}

theorem Regular.choice_at {S : Finset (Sym2 V)} (L : C.Regular S s(x,u) R) :
    ∃ z i j, C.OrdinaryChoice x u z i j := by
  obtain ⟨a,c,z,i,j,hac,_,hc⟩ := L.choice
  rcases Sym2.eq_iff.mp hac with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,hc⟩
  · exact ⟨_,_,_,hc.swap⟩

/-- A tip of a book cannot lie on opposite pages. -/
theorem tip_misses_page (h : IsFeasible (triangles G) F) (hb : I ∈ books F)
    (hf : s(w,b) ∈ fixedEdges I) (hd : d ∈ closings G I) (hx : x ∈ d) :
    ∃ p ∈ I, ∀ e ∈ p, x ∉ e := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hb
  have hv := h.valid _ hi
  have hxw := (hv.base_to_tip hc hf hd (by simp : w ∈ _) hx).1
  have hxb := (hv.base_to_tip hc hf hd (by simp : b ∈ _) hx).1
  obtain ⟨z,heq⟩ : ∃ z, d = s(x,z) := by
    induction d using Sym2.ind with | h a c =>
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,Sym2.eq_swap⟩
  subst d
  have hxz := (show G.Adj x z from (mem_closings.mp hd).1).ne
  refine ⟨tri w b z,by rw [hv.source_at hc hf hd]; simp,?_⟩
  intro e he hxe
  have := endpoint_of_tri he hxe
  grind only

theorem GuardAt.through_w
    (J : C.GuardAt (tri u v x) (tri u w y) m R s(u,v) s(u,w) s(v,w) k)
    (h : IsOptimal (triangles G) F) (hb : I ∈ books (F \ C.B))
    (hf : s(w,b) ∈ fixedEdges I) (hd : d ∈ closings G I) :
    v ∉ d ∧ x ∉ d := by
  have ho := h.feasible.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hi := (mem_filter.mp hb).1
  constructor
  · intro hv
    have hwv := (ho.tip_spoke hb hf hd hv).1
    rw [Sym2.eq_swap] at hwv
    exact C.tag_out h.feasible J.tag (support_subset_occupied hi hwv)
  intro hx
  obtain ⟨hxw,hxn⟩ := ho.tip_spoke hb hf hd hx
  rw [Sym2.eq_swap (a := w) (b := x)] at hxw hxn
  have hsp : C.OrdinarySpoke s(x,w) := ⟨I,hb,hxw,hxn⟩
  have hS := (h.feasible.valid _ J.regular.single).subset (mem_singleton_self _)
  have hvx : G.Adj v x := triangle_subset_edges G hS (by simp [tri] : s(v,x) ∈ _)
  have hvw : G.Adj v w := triangle_subset_edges G J.triad (by simp : s(v,w) ∈ _)
  have hW := triangle_mem G hvx.symm hvw (show G.Adj x w from ho.support_edge hi hxw).symm
  rw [book_sides] at hW
  have hkey : C.LooseKey s(x,v) k := ⟨_,hsp.nonbase,_,J.tag,hW⟩
  have hne := J.demand h.feasible
  have hne' : m ≠ s(x,v) := fun heq => J.regular.clear k (heq.symm ▸ hkey)
  have hm := J.regular.unused
  rw [tri,mem_insert,mem_insert,mem_singleton,Sym2.eq_swap (a := v) (b := x)] at hm
  have heq := (hm.resolve_left hne.symm).resolve_left hne'
  subst m
  obtain ⟨z,i,j,hR⟩ := J.regular.choice_at
  have hs' : {tri x u v} ∈ F := by rw [tri_rotate]; exact J.regular.single
  obtain ⟨_,hxi,he⟩ := C.opposite_spoke h hs' hR hW hsp J.tag
    (J.regular.lists _ J.first hne) (J.regular.clear k)
  obtain rfl := ho.owner hi (mem_filter.mp hR.left).1 hxw hxi
  rcases he with heq|hall
  · have hwz : w = z := by rw [Sym2.eq_iff] at heq; grind only
    subst z
    exact hR.second_spoke (mem_biUnion.mpr ⟨_,C.single_ordinary J.other,by simpa using J.second⟩)
  obtain ⟨p,hp,hh⟩ := tip_misses_page ho hb hf hd hx
  exact (hall p hp).elim (fun he => hh _ he (by simp)) (fun he => hh _ he (by simp))

end Tuza.ColorPlan

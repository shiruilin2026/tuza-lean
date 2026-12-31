import Tuza.FanTurnBase

/-! # Compatibility of a reconfigured base with the original releases -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

namespace ColorPlan
variable {d : Sym2 V}

theorem SpecialInput.with_switch (J : C.SpecialInput P Q u v w x y z d)
    (h : IsOptimal (triangles G) F) (L : C.Switch S P s(u,v) r)
    (hr : r ∉ tri u v w) : False := by
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_sparse h (R := {d})
    (fun _ _ => (card_le_card inter_subset_left).trans (card_singleton _).le)
  obtain ⟨A,D⟩ := L.reconfigure ho hsub hback
  have hn : d ∉ core H := by
    intro hm
    have hh : d ∈ occupied (F \ C.B) := by_contra fun he =>
      hfree _ (by simp) he (core_subset _ hm)
    obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hh
    obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp hm
    obtain rfl := ho.feasible.owner (hsub hi) hj hdi (fixed_subset _ hdj)
    exact C.calls_free h.feasible J.calls (mem_biUnion.mpr ⟨_,hi,hdj⟩)
  obtain ⟨hp,hpc⟩ := mem_filter.mp J.book
  obtain ⟨hq,hqc⟩ := mem_filter.mp J.source_book
  have hdS : d ∉ S := fun hm => C.calls_free h.feasible J.calls
    (mem_biUnion.mpr ⟨_,C.single_ordinary L.single,by simpa using hm⟩)
  have hdP : d ∉ support P :=
    (h.feasible.valid _ (mem_sdiff.mp hq).1).no_joint_request hqc J.source J.input
      (h.feasible.valid _ (mem_sdiff.mp hp).1) hpc
      ⟨_,fixed_subset _ J.base,by simp⟩
      (h.feasible.disjoint (mem_sdiff.mp hq).1 (mem_sdiff.mp hp).1 (J.books_ne h.feasible).symm)
  have hA : Q ∈ books A := mem_filter.mpr ⟨D.keeps _ (hsub hq) (J.books_ne h.feasible).symm
    (fun he => by simp [he] at hqc),hqc⟩
  have hdA := D.off d hdS hdP (fun he => L.outer (he ▸ J.calls.extended_mem)) hn
  obtain ⟨B,hB,hs,hdis,_,hc⟩ := D.optimal.feasible.turn_at_cost hA J.input hdA
  have htb : Disjoint (tri u v w) (occupied B) := by
    refine disjoint_left.mpr fun t ht htb => ?_
    have htA := (mem_insert.mp (hs htb)).resolve_left
      (fun he => J.misses_triangle h.feasible (he ▸ ht))
    have htH := (mem_insert.mp (D.support htA)).resolve_left (fun he => hr (he ▸ ht))
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact D.free htA
    · exact J.exterior (hback htH)
    exact disjoint_left.mp hdis htb J.source
  have hv : ValidGroup (triangles G) {tri u v w} := .inl ⟨_,J.triangle,rfl⟩
  have hdis' : Disjoint (occupied {{tri u v w}}) (occupied B) := by simpa using htb
  have hh := D.optimal.maximal (hv.feasible.union hB hdis')
  rw [score_union (hv.feasible.disjoint_of_occupied (triangles_triple G) hdis'),score_single] at hh
  omega

theorem SpecialFrame.switch_compulsory (J : C.SpecialFrame P u v w x y z)
    (h : IsOptimal (triangles G) F) (L : C.Switch S P s(u,v) r)
    (hr : r ∉ tri u v w) : s(v,w) ∈ C.compulsory := by
  have hg := L.other h J.triangle (book_sides _ _ _) J.exterior hr
  obtain ⟨Q,hQ,hgQ⟩ := mem_biUnion.mp hg
  refine mem_biUnion.mpr ⟨Q,mem_sdiff.mpr ⟨hQ,?_⟩,hgQ⟩
  intro hq
  obtain ⟨d,hd,_⟩ := C.input _ hq
  exact (show C.SpecialInput P Q u v w x y z d from ⟨J,hq,hgQ,hd⟩).with_switch h L hr

end ColorPlan
end Tuza

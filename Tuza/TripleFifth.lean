import Tuza.TripleReduction
import Tuza.MarkEmbed
import Tuza.LateG

/-! # Recovering the fifth contact and the actual mixed ticket at a class G site (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets
variable {p q d t b : Sym2 V} {U W Z : Edges V}

namespace TripleOne
variable (A : C.TripleOne S e f g r t)
include A h


theorem no_first_spoke (hb : (C.baseTriangles e).Nonempty) : ¬ C.HasBasicSpoke f := by
  obtain ⟨k,hk⟩ := base_triangles_nonempty hb
  rintro ⟨T,H⟩
  obtain ⟨P,hP,hne,hm⟩ := A.first_single h hk H.basic
  obtain ⟨_,p,r,hp,hr,rfl⟩ := H
  obtain ⟨q,hq,hqP⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact hne (singleton_injective (h.feasible.owner hP A.single (show q ∈ _ by simpa using hqP)
      (by simpa using A.left)))
  · exact hp.off_single hP hqP
  exact hr (mem_union_left _ (IsFeasible.single_sub hP hqP))

theorem call_on_long (hk : C.Red k) (hq : C.Calls q d) (hm : q ∈ ({e,p,k} : Edges V)) :
    q = p := by
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · obtain ⟨i,hi,hf,_⟩ := hq
    exact False.elim ((mem_sdiff.mp (C.single_nonbase h.feasible A.single A.long)).2
      (mem_biUnion.mpr ⟨_,C.ordinary hi,hf⟩))
  · rfl
  exact False.elim (C.red_out h.feasible hk (core_subset _ hq.base_core))

omit A in
theorem registered {r : Sym2 V}
    (B : C.TripleOne (tri a x y) s(x,y) s(a,x) s(a,y) r s(x,v))
    (H : C.LongJoin a x y v) (ht : T ∈ C.baseTriangles s(x,y)) :
    ∃ N : C.Nomination, N.role = .late ∧ N.paired = false ∧ N.demand = s(a,x) ∧
      C.baseTriangles s(a,x) = {N.contact} ∧ s(x,v) ∈ N.contact ∧
      ∀ c, N.active c → N.lateException c →
        act s(x,y) s(y,v) c ∧ ∃ q ∈ T, (∃ d, C.Calls q d) ∧ ¬act s(x,y) q c := by
  obtain ⟨w,side,he,R⟩ := H.row h.feasible ht
  let N := Nomination.growth R (B.no_first_spoke h ⟨_,ht⟩)
  have eq : N.contact = {s(a,x),s(a,v),s(x,v)} := by
    change tri a v x = _
    rw [tri_swap_last,book_sides]
  have hm : N.contact ∈ C.baseTriangles s(a,x) := by
    obtain ⟨d,hc⟩ := H.base
    have tr := N.triangle h.feasible
    rw [eq] at tr ⊢
    exact C.mem_baseTriangles.mpr ⟨tr,_,_,_,hc,.inl B.mid.basic.1,rfl⟩
  refine ⟨N,rfl,rfl,rfl,eq_singleton_iff_unique_mem.mpr
    ⟨hm,fun _ ha => card_le_one.mp (B.short_lists h).2 _ ha _ hm⟩,by rw [eq]; simp,?_⟩
  intro c ha he'
  obtain ⟨hl,q,_,hq,hc,hn⟩ := N.exception h.feasible rfl ha he'
  exact ⟨hl,q,he.symm ▸ (show q ∈ tri x y w from hq),hc,hn⟩

end TripleOne
end
end Tuza.ColorPlan

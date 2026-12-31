import Tuza.SharedRPriority

/-! # The shared contact with a short spoke partner (Lemma 17.1) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

theorem Regular.end_in_choice (L : C.Regular S m R) (hc : c ∈ m) :
    ∃ p ∈ R.erase m, c ∈ p := by
  obtain ⟨α,β,z,_,_,rfl,rfl,D⟩ := L.choice
  have hn := tri_distinct D.triangle
  refine ⟨s(c,z),mem_erase.mpr ⟨?_,?_⟩,by simp⟩
  · rw [ne_eq,Sym2.eq_iff]; grind only
  rcases Sym2.mem_iff.mp hc with rfl|rfl <;> simp [book_sides]

namespace SharedR
variable (A : C.SharedR u v x w y z d l) (hw : C.OrdinarySpoke s(v,z))
include A h hw

theorem short_side : C.SideContact (tri u v x) s(u,v) s(v,x) s(v,z) s(x,z) := by
  obtain ⟨i,hi,hsp,_⟩ := id hw
  refine ⟨A.short.edge,A.short.other,?_,⟨_,hi,hsp⟩,.inl A.outer⟩
  have hvx : G.Adj v x := triangle_subset_edges G A.short.triangle (by simp : s(v,x) ∈ _)
  have hxz : G.Adj x z := triangle_subset_edges G A.third.triangle (by simp : s(x,z) ∈ _)
  rw [← book_sides]
  exact triangle_mem G hvx hxz (hw.adj h.feasible).symm

theorem spoke_red (B : C.SideContact (tri u w y) s(u,w) k b s)
    (hb : C.OrdinarySpoke b) (hs : s ∉ extended G F) : s = s(v,w) := by
  by_contra hst
  obtain ⟨i,hi,hbi,_⟩ := id hb
  have hd := A.spoke_target h B hb hs hst hi hbi
  have hne : s(v,z) ≠ b := by
    rintro rfl
    obtain ⟨c,hc,hc'⟩ := common_vertex_in_triangle B.triangle
      (by simp : k ∈ _) (by simp : s(v,z) ∈ _)
    have ht := endpoint_of_tri B.edge hc
    have hn := A.distinct
    simp at hn
    rw [Sym2.mem_iff] at hc'
    grind only
  have H := A.join.requests h (A.short_side h hw) B hs A.red_ne hst (A.red_off B).symm hne
  have hvi := ((H.spokes h hw hb).at_book h.feasible hi hbi).1
  exact A.third.call.ordinary_target h A.join.left A.third.edge A.third.red A.third.triangle
    hi hd (z := z) (.inr (.inl (by simp))) ⟨_,hvi,by simp⟩

theorem no_regular (L : C.Regular (tri u w y) m R) (hs : Disjoint R (supplement G F)) :
    False := by
  obtain ⟨i,hi,hvi,_⟩ := id hw
  have J := A.join
  have W : C.CommonContact (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w) :=
    ⟨J.left,J.right,GuardLink.ne J h.feasible,J.first,J.second,.inl J.outer,J.contact⟩
  obtain ⟨p,hp,hpi⟩ := W.short_conflict h J.outer L A.short.edge A.short.other hw A.outer
    (A.short_side h hw).triangle A.red_ne.symm
  have hp' := conflict_support h.feasible hi hvi hpi
  obtain ⟨q,hq,hqo⟩ := W.base_opposite h J.outer L hs A.third.edge A.third.other
    A.third.call A.outer A.third.triangle A.red_ne.symm
  obtain ⟨j,hj,hqj,_⟩ := L.spoke hq
  have hdj : d ∈ support j := by
    obtain ⟨j',hj',hdj',hqj',_⟩ := hqo
    obtain rfl := (h.feasible.mono sdiff_subset).owner hj' (mem_filter.mp hj).1 hqj' hqj
    exact hdj'
  have hlj := A.pair.at_ordinary h.feasible hj hdj
  have hdp {z} := A.third.call.ordinary_target h J.left A.third.edge A.third.red
    A.third.triangle hj hdj (z := z)
  have hpq : p ≠ q := by
    rintro rfl
    obtain rfl := (h.feasible.mono sdiff_subset).owner (mem_filter.mp hi).1
      (mem_filter.mp hj).1 hp' hqj
    exact hdp (z := z) (.inr (.inl (by simp))) ⟨_,hvi,by simp⟩
  have Hp : ¬ OnGroup i u := by
    intro hmu
    have h₀ : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
    have hne := h₀.across_single (C.single_ordinary J.left)
      (by rw [eq_swap]; exact J.first : s(v,u) ∈ _) hi hvi hmu
    obtain ⟨k,hk,huz⟩ := mem_biUnion.mp A.third.call.base_core
    obtain rfl := h₀.owner hk (mem_filter.mp hi).1 (fixed_subset _ huz) hne.1
    exact hne.2 huz
  have Hw : ¬ OnGroup i w := by
    intro hmw
    have H : s(v,w) ∉ occupied F := fun hh => J.outer (mem_union_left _ hh)
    obtain ⟨hi',hic⟩ := mem_filter.mp hi
    have hiF := (mem_sdiff.mp hi').1
    apply J.outer
    apply mem_union_right
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hiF,hic⟩,mem_closings.mpr
      ⟨triangle_subset_edges G J.contact (by simp),fun hh => H (support_subset_occupied hiF hh),?_⟩⟩,
      fun hh => H (core_subset _ hh)⟩
    intro c hc
    rcases Sym2.mem_iff.mp hc with rfl|rfl
    · exact ⟨_,hvi,by simp⟩
    exact hmw
  have Hq : ¬ OnGroup j w :=
    A.short.call.ordinary_target h J.left A.short.edge A.short.red A.short.triangle hj hlj
      (.inr (.inl (by simp)))
  have Hr : ¬ OnGroup j u := hdp (.inl (by simp))
  have HE := eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq))
    (by rw [L.count,card_pair hpq])
  rcases L.endpoint h.feasible J.second with hu|hu
  · obtain ⟨_,he,ht⟩ := L.end_in_choice hu
    rw [← HE,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact Hp ⟨_,hp',ht⟩
    exact Hr ⟨_,hqj,ht⟩
  obtain ⟨_,he,ht⟩ := L.end_in_choice hu
  rw [← HE,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact Hw ⟨_,hp',ht⟩
  exact Hq ⟨_,hqj,ht⟩

end SharedR
end Tuza.ColorPlan

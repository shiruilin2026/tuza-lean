import Tuza.FanTurnSpecial
import Tuza.LatentIndex

/-! # Identification of the book in the fan exchange -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

namespace ColorPlan.SpokeFan
variable (B : C.SpokeFan a x y u P P) (L : C.FanLengths a x y u)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
include B h

theorem same_corners : ∃ v, C.Corners P u v x y := by
  have hn := B.distinct h.feasible
  simp at hn
  obtain ⟨hp,hpc⟩ := mem_filter.mp B.first
  have hxy : s(x,y) ∉ support P :=
    disjoint_right.mp (h.feasible.disjoint (mem_sdiff.mp hp).1 B.single
      (by intro he; simp [he] at hpc)) (by simp [tri])
  rcases corners_at_spoke h.feasible B.first B.left B.offLeft with
    ⟨v,t,K⟩|⟨v,t,K⟩
  · have hr := K.rib B.right B.offRight
    have hd := K.distinct
    simp at hd
    have he : y = v := by unfold Rib at hr; grind only
    exact False.elim (hxy (by rw [he,K.shape,support_pair]; simp [tri]))
  have hr := K.rib B.right B.offRight
  have hd := K.distinct
  simp at hd
  have he : y = t := by unfold Rib at hr; grind only
  subst t
  exact ⟨_,K⟩

theorem corners_distinct (K : C.Corners P u v x y) : [a,u,v,x,y].Nodup := by
  have hn := B.distinct h.feasible
  have hd := K.distinct
  have hv : a ≠ v := by
    rintro rfl
    exact B.outer (mem_union_left _ (support_subset_occupied (mem_sdiff.mp
      (mem_filter.mp B.first).1).1 (fixed_subset _ (by rw [K.fixed,Sym2.eq_swap]; simp))))
  simp at hn hd ⊢
  grind only

theorem turn (K : C.Corners P u v x y) :
    C.Switch (tri x y a) P s(u,v) s(a,u) := by
  have hs : {tri x y a} ∈ F := by rw [← tri_rotate]; exact B.single
  refine ⟨hs,B.first,?_,B.outer⟩
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  have hp := h.feasible.valid _ (mem_sdiff.mp (mem_filter.mp B.first).1).1
  have hv : tri v x y ∈ triangles G := triangle_mem G
    (triangle_subset_edges G (hp.subset (show tri u v x ∈ P by rw [K.shape]; simp))
      (by simp [tri] : s(v,x) ∈ _)) (triangle_subset_edges G hS (by simp [tri] : s(x,y) ∈ _))
    (show G.Adj v y from triangle_subset_edges G
      (hp.subset (show tri u v y ∈ P by rw [K.shape]; simp)) (by simp [tri] : s(v,y) ∈ _)).symm
  rw [K.shape,← tri_rotate a x y]
  exact FanTurn.of_triangles hv (by rw [tri_swap_last]; exact B.triLeft)
    (by rw [tri_swap_last]; exact B.triRight) (B.corners_distinct h K)

include L

theorem companion (K : C.Corners P u v x y) (hav : s(a,v) ∈ G.edgeSet) :
    s(a,v) ∈ extended G F := by
  by_contra hm
  have hxv := K.ordinary h.feasible (show Rib u v x y x v by simp [Rib])
  have hS := (h.feasible.valid _ B.single).subset (mem_singleton_self _)
  have ht : tri a x v ∈ triangles G := triangle_mem G
    (triangle_subset_edges G hS (by simp [tri] : s(a,x) ∈ _)) (h.feasible.support_edge
      (mem_sdiff.mp (mem_filter.mp B.first).1).1 (K.spoke_iff.mpr
        (by simp [Rib] : Rib u v x y x v)).1) (show G.Adj a v from hav).symm
  have hv : C.HasBasicTip a x v :=
    ⟨_,ht,hm,_,hxv.nonbase,tri_edges _ _ _⟩
  have he := (L.first_tip v).mp hv
  have hd := K.distinct
  simp at hd
  grind only

theorem turn_red (K : C.Corners P u v x y) (ht : T ∈ triangles G)
    (he : s(u,v) ∈ T) (hr : s(a,u) ∈ T) : T ⊆ insert s(a,u) (extended G F) := by
  have hd := B.corners_distinct h K
  simp at hd
  have hav := triangle_ends ht hr he (by simp : a ∈ _) (by simp : v ∈ _) (by grind only)
  have heq : T = tri a u v := by
    symm
    apply eq_of_subset_of_card_le
    · rw [book_sides]
      exact insert_subset hr (insert_subset hav (singleton_subset_iff.mpr he))
    have htv := triangle_mem G (show G.Adj a u from triangle_subset_edges G ht hr)
      (triangle_subset_edges G ht he) (show G.Adj a v from triangle_subset_edges G ht hav).symm
    rw [triangles_triple G _ htv,triangles_triple G _ ht]
  have ht' := B.companion L h K (triangle_subset_edges G ht hav)
  rw [heq,book_sides]
  exact insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem ht')
    (singleton_subset_iff.mpr (mem_insert_of_mem
      (mem_union_left _ (in_old_support (B.turn h K).old)))))

end ColorPlan.SpokeFan
end Tuza

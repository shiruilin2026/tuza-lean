import Tuza.FanGuard
import Tuza.PairedChoice
import Tuza.BookAcross

/-! # Freeing three spokes in the latent fan exchange (§10.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {a x y u p z d b : V}
    {i j I J : PageGroup (Sym2 V)} {e f k : Sym2 V}
    (h : IsOptimal (triangles G) F) (R : C.OrdinaryChoice a y p i j)

include h R

theorem OrdinaryChoice.third (hb : I ∈ books (F \ C.B)) (he : e ∈ support I)
    (hn : e ∉ core (F \ C.B)) (ha : s(a,p) ∉ support I) (hy : s(y,p) ∉ support I) :
    Avoidable (F \ D) {e,s(a,p),s(y,p)} := by
  intro B hB
  have hBF := (mem_sdiff.mp hB).1
  by_cases heB : e ∈ support B
  · obtain rfl := h.feasible.owner hBF (mem_sdiff.mp (mem_filter.mp hb).1).1 heB he
    have he' := (show C.OrdinarySpoke e from ⟨_,hb,he,hn⟩).off_core h.feasible sdiff_subset
    obtain ⟨T,hT,hT'⟩ := h.feasible.avoid_noncore he' _ hBF
    exact ⟨T,hT,disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hT',
      disjoint_insert_left.mpr ⟨fun hm => ha (subset_support hT hm),
        disjoint_singleton_left.mpr fun hm => hy (subset_support hT hm)⟩⟩⟩
  obtain ⟨T,hT,hT'⟩ := R.avoid h.feasible sdiff_subset _ hBF
  exact ⟨T,hT,disjoint_insert_left.mpr ⟨fun hm => heB (subset_support hT hm),hT'⟩⟩

theorem OrdinaryChoice.third_gain {P : Finset (Finset (Sym2 V))}
    (hb : I ∈ books (F \ C.B)) (he : e ∈ support I) (hn : e ∉ core (F \ C.B))
    (ha : s(a,p) ∉ support I) (hy : s(y,p) ∉ support I)
    (hd : D ⊆ F) (hp : IsPacking (triangles G) P) (hc : score D + 3 ≤ 3 * P.card)
    (ho : ∀ f ∈ P.biUnion id, f ∈ occupied F → f ∈ occupied D ∨
      f ∈ ({e,s(a,p),s(y,p)} : Finset _))
    (w : AtDemand G F D x y z) (hs : Disjoint (P.biUnion id) (tri x y z)) : False := by
  have hw : IsPacking (triangles G) {tri x y z} :=
    (empty_packing _).insert w.triangle (by simp)
  let X : Finset (Sym2 V) := {e,s(a,p),s(y,p)}
  have hl : (X ∩ occupied (F \ D)).card ≤ 3 :=
    (card_le_card inter_subset_left).trans (by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1))
  refine h.many_avoidable (triangles_triple G) hd hp hw (by simpa using hs)
    (R.third h hb he hn ha hy) ho ?_ ?_ (.inr ?_)
  · simpa using w.partner
  · rw [card_singleton]; unfold X at hl; omega
  · rw [card_singleton]; unfold X at hl; omega

omit R in
theorem FanLengths.exterior (A : C.FanLengths a x y u) (hs : {tri a x y} ∈ F) :
    s(a,u) ∉ extended G F ∧ tri a x u ∈ triangles G ∧ tri a y u ∈ triangles G := by
  have hx := (A.first_tip u).mpr rfl
  have hy := (A.second_tip u).mpr rfl
  exact ⟨(C.fan_basic_keys h hs hx hy).1.1,hx.choose_spec.1,hy.choose_spec.1⟩

theorem FanLengths.apart (A : C.FanLengths a x y u) (hs : {tri a x y} ∈ F) :
    [a,x,y,u,p].Nodup := by
  obtain ⟨hout,hx,hy⟩ := A.exterior h hs
  have h₀ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have h₁ := tri_distinct hx
  have h₂ := tri_distinct hy
  have h₃ := tri_distinct R.triangle
  have hpx : p ≠ x := by
    rintro rfl
    exact R.first_spoke (mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simp [tri]⟩)
  have hpu : p ≠ u := by
    rintro rfl
    exact hout (mem_union_left _ (support_subset_occupied
      (mem_sdiff.mp (mem_filter.mp R.left).1).1 R.first))
  simp
  grind only

end Tuza.ColorPlan

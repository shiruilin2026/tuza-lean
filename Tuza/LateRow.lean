import Tuza.LateSingleton
import Tuza.TicketMixed

/-! # Coordinates of a growing singleton triple (§21)

Extract the actual vertices used by the class G ticket. This identifies
both old short contacts, the forced option and every possible second
contact on the long demand, including a marked one. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
  {e f g r t k : Sym2 V} {a x y u v : V}

theorem two_red_sides (hs : {tri a x y} ∈ F) (hr : r ∉ extended G F)
    (ht : {s(a, x), f, r} ∈ triangles G) (hu : {s(a, y), g, r} ∈ triangles G)
    (hxy : x ≠ y) : ∃ u, r = s(a, u) ∧ f = s(x, u) ∧ g = s(y, u) := by
  have hn : r ≠ s(a, x) ∧ r ≠ s(a, y) ∧ r ≠ s(x, y) := by
    have hno (e) (he : e ∈ tri a x y) : r ≠ e := fun hh =>
      hr (mem_union_left _ (IsFeasible.single_sub hs (hh.symm ▸ he)))
    exact ⟨hno _ (by simp [tri]), hno _ (tip_edge _ _ _), hno _ (by simp [tri])⟩
  obtain ⟨b, c, u, hh, rfl, rfl, _⟩ := named_contact ht rfl
  obtain ⟨d, w, v, hi, rfl, he, _⟩ := named_contact hu rfl
  simp only [ne_eq, Sym2.eq_iff] at hn hh hi he
  refine ⟨u, ?_⟩
  simp only [Sym2.eq_iff]
  grind only

theorem TripleOne.coordinates (A : C.TripleOne S e f g r t) (h : IsFeasible (triangles G) F) :
    ∃ a x y, S = tri a x y ∧ e = s(x, y) ∧ f = s(a, x) ∧ g = s(a, y) := by
  have ht := (h.valid _ A.single).subset (mem_singleton_self _)
  have heq : S = {f, g, e} := (eq_of_subset_of_card_le
    (insert_subset A.left (insert_subset A.right (singleton_subset_iff.mpr A.long)))
    (by rw [triangles_triple G _ ht, card_insert_of_notMem (by simp [A.fg, A.ef.symm]),
      card_pair A.eg.symm])).symm
  obtain ⟨a, x, y, hf, hg, he, hh⟩ := named_contact ht heq
  exact ⟨a, x, y, hh, he, hf, hg⟩

structure LongJoin (C : ColorPlan G F) (a x y v : V) : Prop extends C.TicketUse a v x where
  site : {tri a x y} ∈ F
  longEdge : s(y, v) ∈ occupied (F \ C.B) \ bases (F \ C.B)
  longTri : {s(x, y), s(y, v), s(x, v)} ∈ triangles G

namespace TripleOne
variable (A : C.TripleOne (tri a x y) s(x, y) s(a, x) s(a, y) r t)
  (h : IsFeasible (triangles G) F)
include h A

theorem paired_red :
    ∃ u, r = s(a, u) ∧ s(x, u) ∈ occupied (F \ C.B) \ bases (F \ C.B) ∧
      s(y, u) ∈ occupied (F \ C.B) \ bases (F \ C.B) ∧
      {s(a, x), s(x, u), s(a, u)} ∈ triangles G ∧ {s(a, y), s(y, u), s(a, u)} ∈ triangles G := by
  obtain ⟨hr, p, hp, ht⟩ := A.first.basic
  obtain ⟨_, q, hq, hu⟩ := A.second.basic
  have hxy := (tri_distinct ((h.valid _ A.single).subset (mem_singleton_self _))).2.1
  obtain ⟨u, rfl, rfl, rfl⟩ := two_red_sides A.single hr ht hu hxy
  exact ⟨u, rfl, hp, hq, ht, hu⟩

theorem long_join (J : C.BaseKey s(a, x) t) : ∃ v, t = s(x, v) ∧ C.LongJoin a x y v := by
  obtain ⟨p, d, q, hp, hq, _, ht⟩ := J
  obtain ⟨hr, w, hw, hu⟩ := A.mid.basic
  obtain rfl := C.exterior_tag hq hr
  have hs : {tri x a y} ∈ F := by rw [tri_swap]; exact A.single
  have hay := (tri_distinct ((h.valid _ A.single).subset (mem_singleton_self _))).2.2.symm
  rw [eq_swap (a := a) (b := x)] at ht
  obtain ⟨v, rfl, rfl, rfl⟩ := two_red_sides hs hr ht hu hay
  exact ⟨v, rfl, ⟨⟨d, hp⟩, ⟨_, A.single, A.left⟩,
    TicketOuter.rev ⟨triangle_subset_edges G ht (by simp : s(x, v) ∈ _), hr⟩⟩, A.single, hw, hu⟩

end TripleOne

theorem LongJoin.row (A : C.LongJoin a x y v) (_h : IsFeasible (triangles G) F)
    (ht : T ∈ C.baseTriangles s(x, y)) :
    ∃ w side, T = tri x y w ∧ C.MixedRow a v x y w side := by
  have hn : T ≠ tri x y v := by
    intro he
    subst T
    obtain ⟨_, f, d, t, hf, hr, heq⟩ := C.mem_baseTriangles.mp ht
    have hm : s(x, v) ∈ ({s(x, y), f, t} : Finset _) := heq ▸ tip_edge x y v
    have hxt : s(x, v) = t := by
      rw [mem_insert, mem_insert, mem_singleton] at hm
      have hno : s(x, v) ∉ occupied F := fun hh => A.red.rev.out (mem_union_left _ hh)
      exact (hm.resolve_left (ne_of_mem_of_not_mem
        (IsFeasible.single_sub A.site (show s(x, y) ∈ _ by simp [tri])) hno).symm).resolve_left
        (ne_of_mem_of_not_mem (in_old_support (core_subset _ hf.base_core)) hno).symm
    subst t
    obtain rfl := partner_of_same_red
      (show {s(x, y), f, s(x, v)} ∈ triangles G by rw [← heq]; exact (C.mem_baseTriangles.mp ht).1)
      A.longTri
    obtain ⟨i, hi, hfi, _⟩ := hf
    exact (mem_sdiff.mp A.longEdge).2 (mem_biUnion.mpr ⟨_, C.ordinary hi, hfi⟩)
  obtain ⟨ht, f, d, t, hf, hr, heq⟩ := C.mem_baseTriangles.mp ht
  have had := triangle_subset_edges G ht (show t ∈ T by simp [heq])
  have hblue := C.nonbase_blue A.longEdge
  rw [eq_swap (a := y) (b := v)] at hblue
  obtain ⟨i, j, w, hxy, rfl, rfl, hh⟩ := named_contact ht heq
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact ⟨w, false, hh, A.toTicketUse, A.site, hblue,
      fun he => hn (by rw [hh, he]), .first ⟨_, hf⟩ had hr⟩
  rw [tri_swap] at hh
  exact ⟨w, true, hh, A.toTicketUse, A.site, hblue,
    fun he => hn (by rw [hh, he]), .second ⟨_, hf⟩ had hr⟩

end Tuza.ColorPlan

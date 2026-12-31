import Tuza.BaseOptions
import Tuza.PairNonbase
import Tuza.OppositeTrade

/-! # Restricting the input in the four-demand path (§5)

Use an input avoiding y for a contact at either ax or bx. If the
input meets c, the source already supplies bc. At ax the alternative
would put the omission ac next to a spoke and a loose edge.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y u v t w p q : V} {d e r f : Sym2 V} {U : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem BaseOption.open_source (W : C.BaseOption p x u d r) (hs : {S} ∈ F) (he : s(p, x) ∈ S) :
    ∃ H U f, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      BaseOpening G H U (tri p x u) s(p, x) d ∧ U ∈ C.release ∧ f ∈ fixedEdges U ∧
      tri p x u = {s(p, x),f,r} := by
  obtain ⟨f,hf,heq⟩ := W.data
  obtain ⟨H,U,ho,hsub,hback,R⟩ := hf.opening h hs he W.red W.triangle heq
  obtain ⟨i,hi,hfi,_⟩ := hf
  have hiH := hsub (mem_filter.mp (C.ordinary hi)).1
  have hfn : f ≠ s(p, x) := by
    intro hh
    have hc := triangles_triple G _ W.triangle
    rw [heq,hh,insert_idem] at hc
    have := card_le_two (a := s(p, x)) (b := r)
    omega
  have hfu := (R.old f (by simp [heq]) (support_subset_occupied hiH
    (fixed_subset _ hfi))).resolve_left hfn
  obtain rfl := ho.feasible.owner hiH (mem_filter.mp R.book).1 (fixed_subset _ hfi)
    (fixed_subset _ hfu)
  exact ⟨_,_,_,ho,hsub,hback,R,hi,hfi,heq⟩

theorem BaseOption.ends_data (W : C.BaseOption p x u d r)
    (heq : tri p x u = {s(p, x),f,r}) :
    (f = s(p, u) ∧ r = s(x, u)) ∨ (f = s(x, u) ∧ r = s(p, u)) := by
  have hp := tip_edge p x u
  have hx : s(x, u) ∈ tri p x u := by simp [tri]
  rw [heq,mem_insert,mem_insert,mem_singleton] at hp hx
  have hd := tri_distinct W.triangle
  have hne : s(p, u) ≠ s(x, u) := by rw [ne_eq,Sym2.eq_iff]; grind only
  simp only [Sym2.eq_iff] at hp hx ⊢
  grind only

theorem BaseOption.input_away_from (W : C.BaseOption p x u d r)
    (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : s(p, x) ∈ S)
    {v : V} (hv : OnGroup {S} v) : v ∉ d := by
  obtain ⟨f,⟨i,hi,hfi,hdi⟩,heq⟩ := W.data
  obtain ⟨hi,hc⟩ := mem_filter.mp (C.ordinary hi)
  exact fun hm => hf.input_off_single hs (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hc⟩)
    hfi hdi he W.triangle (by simp [heq]) (by simp [heq]) hm hv

namespace PairFrame
variable (M : C.PairFrame E a b c x y) (L : C.OmittedSet E)
include M

theorem input_left (hf : IsFeasible (triangles G) F) (hp : p = a ∨ p = b)
    (W : C.BaseOption p x u d r) : a ∉ d ∧ b ∉ d ∧ x ∉ d := by
  have he : s(p, x) ∈ tri a b x := by rcases hp with rfl|rfl <;> simp [book_sides]
  have hh {z : V} := W.input_away_from hf M.abx he (v := z)
  exact ⟨hh ⟨s(a, b),by simp [tri],by simp⟩,hh ⟨s(a, b),by simp [tri],by simp⟩,
    hh ⟨s(a, x),by simp [book_sides],by simp⟩⟩

include h hinj L
theorem input_c_source (hp : p = a ∨ p = b) (W : C.BaseOption p x u d r)
    (hi : U ∈ C.release) (hfi : f ∈ fixedEdges U) (hdi : d ∈ closings G U)
    (heq : tri p x u = {s(p, x),f,r}) (hc : c ∈ d) : s(b, c) ∈ support U := by
  have hn := M.nodup
  simp at hn
  have hib := C.ordinary hi
  obtain ⟨hio,hic⟩ := mem_filter.mp hib
  have hiF := (mem_sdiff.mp hio).1
  have hv := h.feasible.valid U hiF
  rcases W.ends_data heq with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · have hpc := (hv.base_to_tip hic hfi hdi (by simp : p ∈ s(p, u)) hc).2
    rcases hp with rfl|rfl
    · have hne : U ≠ {tri p c y} := by rintro rfl; simp at hic
      exact False.elim (disjoint_left.mp (h.feasible.disjoint hiF M.acy hne) hpc (by simp [tri]))
    exact hpc
  obtain ⟨huc,huc'⟩ := hv.base_to_tip hic hfi hdi (by simp : u ∈ s(x, u)) hc
  rw [Sym2.eq_swap] at huc'
  have hpc : G.Adj p c := by
    have he : s(p, c) ∈ tri a b c := by rcases hp with rfl|rfl <;> simp [book_sides]
    exact triangle_subset_edges G M.abc he
  have hpu : G.Adj p u := triangle_subset_edges G W.triangle (tip_edge _ _ _)
  have hT := triangle_mem G hpc (h.feasible.support_edge hiF huc') hpu.symm
  rw [tri_edges] at hT
  rcases hp with rfl|rfl
  · have hnc : s(c, u) ∉ core (F \ C.B) := by
      intro hm
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hm
      obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ hj') huc'
      have hsize := hv.fixed_card (triangles_triple G)
      rw [ite_eq_left hic] at hsize
      have hh := card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ hj' _ hfi
      rw [Sym2.eq_iff] at hh
      grind only
    obtain ⟨_,hk⟩ := W.tag
    exact False.elim (L.not_loose h hinj M.ac
      (.inr ⟨support_subset_occupied hio huc',hnc⟩) hT hk)
  obtain ⟨j,hj,hbc,_⟩ := M.bc
  by_contra hh
  have hne : j ≠ U := fun he => hh (he ▸ hbc)
  exact C.no_two_books h hT rfl (C.red_out h.feasible W.red) (C.nonbase_blue M.bc.nonbase)
    (C.released_blue h.feasible hi huc') hj hib hne hbc huc'

end PairFrame
end Tuza.ColorPlan

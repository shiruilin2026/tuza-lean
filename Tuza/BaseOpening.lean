import Tuza.SingleMark
import Tuza.BaseOverlap

/-! # Exposing a single base contact while keeping arbitrary basic witnesses -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {U : PageGroup (Sym2 V)} {a b u : V} {e f d r : Sym2 V}

/-- A base contact available for a batch exchange. Its input avoids
the new core. It may be used again on a witness spoke. -/
structure BaseOpening (G : SimpleGraph V) (H : GroupFamily (Sym2 V))
    (U : PageGroup (Sym2 V)) (T : Finset (Sym2 V)) (e d : Sym2 V) : Prop where
  book : U ∈ books H
  triangle : T ∈ triangles G
  closing : d ∈ closings G U
  off : d ∉ core H
  away : d ∉ T
  old : ∀ x ∈ T, x ∈ occupied H → x = e ∨ x ∈ fixedEdges U

theorem Calls.extended_mem (hc : C.Calls f d) : d ∈ extended G F := by
  obtain ⟨i,hi,_,hd⟩ := hc
  by_cases hm : d ∈ core F
  · exact mem_union_left _ (core_subset _ hm)
  obtain ⟨hi,hic⟩ := mem_filter.mp (C.ordinary hi)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨_,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hic⟩,hd⟩,hm⟩)

theorem Calls.opening (hc : C.Calls f d) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : e ∈ S) (hr : C.Red r) (ht : T ∈ triangles G)
    (heq : T = {e,f,r}) :
    ∃ H U, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      BaseOpening G H U T e d := by
  have hu : {e,f,r} ∈ triangles G := heq ▸ ht
  have sep (i) (hi : i ∈ C.B) : (({r,d} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have hh : d ∈ C.zone i → r ∉ C.zone i := fun hd =>
      hc.block_misses h hs he hr hu hi hd hu he (by simp) (by simp)
    apply card_le_one.mpr
    simp only [mem_inter,mem_insert,mem_singleton]
    grind only
  obtain ⟨H,ho,hsub,hocc,hout⟩ := C.expose_sparse h sep
  have hro := hout r (by simp) (C.red_out h.feasible hr)
  have hn : d ∉ core H := by
    intro hm
    have hh : d ∈ occupied (F \ C.B) := by_contra fun he' =>
      hout _ (by simp) he' (core_subset H hm)
    obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hh
    obtain ⟨j,hj,hd'⟩ := mem_biUnion.mp hm
    obtain rfl := ho.feasible.owner (hsub hi) hj hd (fixed_subset _ hd')
    exact C.calls_free h.feasible hc (mem_biUnion.mpr ⟨_,hi,hd'⟩)
  obtain ⟨U,hU,hf,hd⟩ := hc
  obtain ⟨hU,hc⟩ := mem_filter.mp (C.ordinary hU)
  have hbook : U ∈ books F := mem_filter.mpr ⟨(mem_sdiff.mp hU).1,hc⟩
  refine ⟨H,U,ho,hsub,hocc,mem_filter.mpr ⟨hsub hU,hc⟩,ht,hd,hn,?_,?_⟩
  · intro hm
    obtain ⟨x,hx,hx'⟩ := common_vertex_in_triangle ht (by simp [heq] : e ∈ T) hm
    exact h.feasible.input_off_single hs hbook hf hd he ht (by simp [heq]) (by simp [heq])
      hx' ⟨e,by simpa using he,hx⟩
  · intro x hx hm
    rw [heq,mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr hf
    · exact False.elim (hro hm)

theorem HasBaseTip.opening (w : C.HasBaseTip a b u) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : s(a,b) ∈ S) :
    ∃ H U d, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      d ∈ extended G F ∧ BaseOpening G H U (tri a b u) s(a,b) d := by
  obtain ⟨ht,_,d,_,hc,hr,heq⟩ := w
  obtain ⟨H,U,ho,hsub,hocc,hb⟩ := hc.opening h hs he hr ht heq
  exact ⟨H,U,d,ho,hsub,hocc,hc.extended_mem,hb⟩

end Tuza.ColorPlan

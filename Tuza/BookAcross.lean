import Tuza.BookCorners

/-! # Which member of each short demand meets the common book? -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {δ : V}

theorem exterior_miss (hi : i ∈ books (F \ C.B)) (he : s(u,v) ∈ G.edgeSet)
    (ho : s(u,v) ∉ extended G F) (hu : OnGroup i u) : ¬ OnGroup i v := by
  intro hv
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  have hif := (mem_sdiff.mp hi).1
  have hx : s(u,v) ∉ occupied F := fun hh => ho (mem_union_left _ hh)
  have hc : s(u,v) ∈ closings G i := by
    refine mem_closings.mpr ⟨he,fun hm => hx (support_subset_occupied hif hm),?_⟩
    intro x hh
    rcases Sym2.mem_iff.mp hh with rfl|rfl <;> assumption
  exact ho (mem_union_right _ (mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hif,hic⟩,hc⟩,fun hh => hx (core_subset _ hh)⟩))

namespace Corners
variable (K : C.Corners i α β γ δ)
include h K

theorem across (hc : C.Calls s(v,y) d) (hv : OnGroup i v)
    (hw : Rib α β γ δ y z) : Rib α β γ δ v z := by
  have hn := K.not_rib h.feasible hc
  rw [K.on_iff] at hv
  unfold Rib at *
  grind only

theorem no_outer (hc : C.Calls s(v,y) d) (hv : OnGroup i v)
    (hw : Rib α β γ δ y z)
    (hvw : s(v,w) ∈ G.edgeSet) (hvw' : s(v,w) ∉ extended G F)
    (hwz : s(w,z) ∈ G.edgeSet) (hwz' : s(w,z) ∉ extended G F) : False := by
  have hsp := (K.ordinary h.feasible (K.across h hc hv hw)).nonbase
  have hvz := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp K.book).1).1
    (K.spoke_iff.mpr (K.across h hc hv hw)).1
  refine C.no_two_loose h hsp (f := s(v,w)) (g := s(w,z)) ?_
    (k := s(v,w)) (l := s(w,z)) (.inl ⟨hvw',rfl⟩) (.inl ⟨hwz',rfl⟩)
  rw [insert_comm,← book_sides]
  exact triangle_mem G hvw hwz (show G.Adj v z from hvz).symm

theorem no_base (hc : C.Calls s(v,y) d) (hv : ¬ OnGroup i v)
    (hred : s(v,z) ∈ G.edgeSet) (hout : s(v,z) ∉ extended G F) :
    ¬ Rib α β γ δ y z := by
  intro hh
  have hyz := (K.spoke_iff.mpr hh).1
  have he := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp K.book).1).1 hyz
  have hblue := hc.blue h.feasible
  obtain ⟨j,hj,hf,_⟩ := hc
  have hj' := C.ordinary hj
  have hvy := h.feasible.support_edge (mem_sdiff.mp (mem_filter.mp hj').1).1 (fixed_subset _ hf)
  have htri := triangle_mem G (show G.Adj v y from hvy)
    (show G.Adj y z from he) (show G.Adj v z from hred).symm
  have hne : j ≠ i := by
    rintro rfl
    exact hv ⟨_,fixed_subset _ hf,by simp⟩
  exact C.no_two_books h htri (tri_edges _ _ _) (fun hm => hout (mem_union_left _ (in_old_support hm)))
    hblue (C.nonbase_blue (K.ordinary h.feasible hh).nonbase) hj' K.book hne (fixed_subset _ hf) hyz

end Corners
end Tuza.ColorPlan


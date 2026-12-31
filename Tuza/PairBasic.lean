import Tuza.PairExchange
import Tuza.BasicCycle

/-! # Two omissions with basic lists allowing fixed short fan tips -/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F) (hc : C.NoCross b c x y)

include M h hc

/-- A chord only rules out the other extra at each end of the path. -/
theorem end_choice (he : s(u, v) ∈ tri a b x ∪ tri a c y)
    (hedge : s(v, t) = s(x, y)) (q : OuterEdge G F v t) (hw : C.AvoidsExtra u v) :
    ∃ w, AtDemand G F (pairGroups a b c x y) u v w ∧ w ∉ ({a,b,c,x,y} : Finset V) := by
  obtain ⟨w,⟨k,hk⟩,hn⟩ := hw t
  have hwt : w ≠ t := fun hh => (hh ▸ hn.resolve_left (not_not.mpr hh)) q
  have hwv := (tri_distinct hk.1).2.1.symm
  have hout : w ∉ ({a,b,c,x,y} : Finset V) := by
    intro hm
    have heq := (M.forced_chord h.feasible hc he hk.openTip hm).1.trans hedge.symm
    obtain ⟨_,_,hT⟩ := hk.openTip.edge
    have hmem := (hk.openTip.ends hT).2
    rw [heq,Sym2.mem_iff] at hmem
    exact hwt (hmem.resolve_left hwv)
  have hd : pairGroups a b c x y ⊆ F := Subset.trans M.removed_sub sdiff_subset
  exact ⟨w,HasBasicTip.ready ⟨k,hk⟩ h.feasible hd removed_within hout
    (by rw [removed_support]; exact he),hout⟩

theorem no_pair_basic
    (hp : PathFour (C.HasBasicTip b x) (C.HasBasicTip a x)
      (C.HasBasicTip a y) (C.HasBasicTip c y))
    (hx : C.AvoidsExtra b x) (hy : C.AvoidsExtra c y) : False := by
  by_cases hxy : OuterEdge G F x y
  · obtain ⟨_,h₀,t₀⟩ := M.end_choice h hc (by simp [tri]) rfl hxy hx
    obtain ⟨_,h₃,t₃⟩ := M.end_choice h hc (by simp [tri]) Sym2.eq_swap hxy.flip hy
    obtain ⟨_,hq⟩ := Prepared.chordEnds M.nodup h₀ t₀ h₃ t₃
    exact M.chord_prepared h sdiff_subset (M.chord_triangle h.feasible hxy.1) hxy.free hq
  exact M.basic_path h hc (fun hm => by_contra fun hn => hxy ⟨hm,hn⟩) hp

/-- A list-pair at each single covers the ordinary and fixed-tip fan
cases. Adjacent prescribed tips need to be distinct. -/
theorem no_pair_lists
    (hL : ListPair (C.HasBasicTip b x) (C.HasBasicTip a x))
    (hR : ListPair (C.HasBasicTip a y) (C.HasBasicTip c y))
    (hadj : AdjacentTips (C.HasBasicTip a x) (C.HasBasicTip a y))
    (hx : C.AvoidsExtra b x) (hy : C.AvoidsExtra c y) : False :=
  M.no_pair_basic h hc (path_four_pairs hL hR hadj) hx hy

end Tuza.ColorPlan.PairFrame

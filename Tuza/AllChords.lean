import Tuza.BasicCycle
import Tuza.FanGap

/-! # Excluding three omissions with basic lists, including fans -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

structure EndLists (C : ColorPlan G F) (a b x : V) : Prop where
  first : C.AvoidsExtra a x
  second : C.AvoidsExtra b x
  long : Two (C.HasBasicTip a x) ∨ Two (C.HasBasicTip b x)

theorem EndLists.swap (L : C.EndLists a b x) : C.EndLists b a x :=
  ⟨L.second,L.first,L.long.symm⟩

theorem EndLists.both (p : Two (C.HasBasicTip a x)) (q : Two (C.HasBasicTip b x)) :
    C.EndLists a b x := ⟨p.avoidsExtra,q.avoidsExtra,.inl p⟩

theorem BasicPair.flip (A : C.BasicPair a b x) : C.BasicPair b a x := by
  rcases A with ⟨p,q,l⟩|⟨hu,hx,hl⟩|⟨hu,hx,hl⟩
  · exact .ordinary q p l.symm
  · exact .shortLast hu hx hl
  · exact .shortFirst hu hx hl

include h in
theorem EndLists.fan {u : V} (hs : {tri a b x} ∈ F)
    (hu : C.HasBasicTip a b u) (hx : FixedTip (C.HasBasicTip a x) u)
    (hl : Three (C.HasBasicTip b x)) : C.EndLists a b x := by
  obtain ⟨p,q,_,hp,hq,_,hn,_,_⟩ := hl
  have h2 : Two (C.HasBasicTip b x) := ⟨p,q,hp,hq,hn⟩
  refine ⟨?_,h2.avoidsExtra,.inr h2⟩
  have hw := (hx u).mpr rfl
  have hkey := (C.fan_basic_keys h hs hu hw).1
  refine fun _ => ⟨u,hw,.inr fun ho => ?_⟩
  obtain ⟨_,ht⟩ := hw
  rcases h.single_side hs (tip_edge _ _ _) ht.1 with hm|hm
  · exact hkey.1 (mem_union_left _ hm)
  · exact ho.free hm

include h in
theorem BasicPair.ends (A : C.BasicPair a b x) (hs : {tri a b x} ∈ F) :
    C.EndLists a b x := by
  rcases A with ⟨p,q,_⟩|⟨hu,hx,hl⟩|⟨hu,hx,hl⟩
  · exact .both p q
  · exact .fan h hs hu hx hl
  · exact (EndLists.fan h (by rw [tri_swap]; exact hs) hu hx hl).swap

namespace ThreeFrame
include M h

theorem outer_xy (q : OuterEdge G F x y)
    (A : C.EndLists a b x) (B : C.EndLists b c z) (D : C.EndLists c a y) : False := by
  by_cases hx : OuterEdge G F x z
  · exact M.two_outer h q hx D.first
  by_cases hy : OuterEdge G F y z
  · exact M.swapBC.two_outer h q.flip hy A.second
  rcases B.long with hb|hc
  · exact M.one_outer h q hx hy A.second D.first hb
  · exact M.swapBC.one_outer h q.flip hy hx D.first A.second hc

theorem all_chords (A : C.EndLists a b x) (B : C.EndLists b c z)
    (D : C.EndLists c a y) (cy : C.BasicCycle a b c x y z) : False := by
  by_cases q : OuterEdge G F x y
  · exact M.outer_xy h q A B D
  by_cases r : OuterEdge G F x z
  · exact M.swapAB.outer_xy h r A.swap D.swap B.swap
  by_cases t : OuterEdge G F y z
  · exact M.swapBC.swapAB.outer_xy h t D A B
  exact M.no_outer_cycle h q r t cy

theorem no_three_basic (L : C.OmittedSet E)
    (A : C.BasicPair a b x) (B : C.BasicPair b c z) (D : C.BasicPair c a y) : False :=
  M.all_chords h (A.ends h M.abx) (B.ends h M.bcz)
    (D.ends h (by rw [tri_swap]; exact M.acy)) (M.basic_cycle h L A B D)

theorem no_three_two (p : Two (C.HasBasicTip a x)) (q : Two (C.HasBasicTip b x))
    (r : Two (C.HasBasicTip b z)) (s : Two (C.HasBasicTip c z))
    (t : Two (C.HasBasicTip c y)) (u : Two (C.HasBasicTip a y)) : False :=
  M.all_chords h (.both p q) (.both r s) (.both t u) (cycle_six p q r s t u)

end ThreeFrame
end Tuza.ColorPlan

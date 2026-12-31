import Tuza.ChosenCycle

/-! # Chordless cycles of ordinary strong singles and fans -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

include h in
theorem OrdinaryPair.cases_for_cycle (A : C.OrdinaryPair a b x) (hs : {tri a b x} ∈ F) :
    C.BasicPair a b x ∨ C.OrdinaryGap a b x ∧ C.TwoDemands a b x := by
  rcases A with (A|A)|A
  · exact .inl A
  · exact .inr ⟨A.gap,A.two⟩
  · exact .inr ⟨A.gap,A.two h hs⟩

theorem NoChords.no_outer (hn : C.NoChords x y z) : NoOuterChords G F x y z := by
  intro r hr he
  by_contra hout
  exact hn r hr he r (.inl ⟨hout,rfl⟩)

include M h hn in
theorem ThreeFrame.no_ordinary_cycle (L : C.OmittedSet E) (A : C.OrdinaryPair a b x)
    (B : C.OrdinaryPair b c z) (D : C.OrdinaryPair c a y) : False := by
  have hs : {tri c a y} ∈ F := by rw [tri_swap]; exact M.acy
  rcases A.cases_for_cycle h M.abx with a' | ⟨ga,ta⟩ <;>
    rcases B.cases_for_cycle h M.bcz with b' | ⟨gb,tb⟩ <;>
    rcases D.cases_for_cycle h hs with d' | ⟨gd,td⟩
  · exact M.no_three_basic h L a' b' d'
  · exact M.no_one_gap h L a' b' gd hn.no_outer
  · exact M.spin.no_one_gap h L d' a' gb hn.spin.no_outer
  · exact M.spin.spin.two_flexible h hn.spin.spin tb td A
  · exact M.spin.spin.no_one_gap h L b' d' ga hn.spin.spin.no_outer
  · exact M.spin.two_flexible h hn.spin td ta B
  · exact M.two_flexible h hn ta tb D
  · exact M.two_flexible h hn ta tb D

end Tuza.ColorPlan

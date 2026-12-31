import Tuza.BaseCycle

/-! # Finishing a six-cycle with one exceptional list -/
namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

include M h
theorem no_full_first (ho : NoOuterChords G F x y z)
    (hcy : CycleSix (C.FullTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z)
      (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  have hn {u v} (he : s(u,v) ∈ tri x y z) : ¬ OuterEdge G F u v :=
    fun q => q.2 (ho _ he q.1)
  have hm := M.no_mark_outer h (hn (by simp [book_sides])) (hn (by simp [book_sides]))
    (hn (by simp [book_sides]))
  obtain ⟨u,v,w,l,m,n,hf,ht⟩ := hcy
  rcases hf with hf|hf|hf
  · exact hm ⟨u,v,w,l,m,n,.inl hf,ht⟩
  · exact hm ⟨u,v,w,l,m,n,.inr hf,ht⟩
  · exact M.no_base_first h ho ⟨u,v,w,l,m,n,hf,ht⟩

theorem no_one_gap (L : C.OmittedSet E)
    (A : C.BasicPair a b x) (B : C.BasicPair b c z) (D : C.OrdinaryGap c a y)
    (ho : NoOuterChords G F x y z) : False := by
  rcases M.one_gap_cycle h L A B D with hc|hc
  · exact M.swapBC.swapAB.no_full_first h ho.swapBC.swapAB hc.rotate.rotate.rotate.rotate
  · exact M.swapBC.no_full_first h ho.swapBC hc.reverse

/-- When either of the two length-two lists can be enlarged,
two bounding fans are allowed, including in the presence of chords. -/
theorem no_gap_any_chord (L : C.OmittedSet E)
    (A : C.BasicPair a b x) (B : C.BasicPair b c z) (D : C.OrdinaryGap c a y)
    (hd : C.EndLists c a y) : False := by
  have ha := A.ends h M.abx
  have hb := B.ends h M.bcz
  by_cases q : OuterEdge G F x y
  · exact M.outer_xy h q ha hb hd
  by_cases r : OuterEdge G F x z
  · exact M.swapAB.outer_xy h r ha.swap hd.swap hb.swap
  by_cases t : OuterEdge G F y z
  · exact M.swapBC.swapAB.outer_xy h t hd ha hb
  exact M.no_one_gap h L A B D (.of_edges q r t)

end Tuza.ColorPlan.ThreeFrame

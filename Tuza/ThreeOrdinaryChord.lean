import Tuza.ThreeChordPath

/-! # Three omissions with at least one chord, ordinary strong singles and fans (§5) -/

namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (A : C.OrdinaryPair a b x) (B : C.OrdinaryPair b c z) (D : C.OrdinaryPair c a y)

include M h A B D

/-- A second loose chord, if present, can be used with xy. -/
theorem ordinary_outer_chord (q : OuterEdge G F x y) : False := by
  have honly : C.OnlyXY x y z := by
    intro r hr he k ht
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · rfl
    · exact False.elim (M.swapAB.ordinary_two_chords h B.flip he ht q)
    · exact False.elim (M.swapBC.swapAB.ordinary_two_chords h B he ht q.flip)
  exact M.ordinary_only_xy h q honly A B D

/-- All arrangements of exterior and block chords. -/
theorem no_ordinary_chord (hc : ¬ C.NoChords x y z) : False := by
  by_cases q : OuterEdge G F x y
  · exact M.ordinary_outer_chord h A B D q
  by_cases r : OuterEdge G F x z
  · exact M.swapAB.ordinary_outer_chord h A.flip D.flip B.flip r
  by_cases s : OuterEdge G F y z
  · exact M.spin.ordinary_outer_chord h D A B s
  have hn := NoOuterChords.of_edges q r s
  apply hc
  intro e he hg k hk
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact M.ordinary_block_path h A B D hn hg hk
  · exact M.swapAB.ordinary_block_path h A.flip D.flip B.flip hn.swapAB hg hk
  · exact M.spin.ordinary_block_path h D A B hn.swapBC.swapAB hg hk

end Tuza.ColorPlan.ThreeFrame

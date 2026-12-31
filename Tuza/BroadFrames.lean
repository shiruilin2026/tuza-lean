import Tuza.BroadPair

/-! # Every arrangement of broad pairs, with arbitrary chords and crosses -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z)
include M

theorem spin : C.ThreeFrame E c a b y z x := M.swapBC.swapAB

include h
theorem two_enlarged (A : C.Enlargeable a b x) (B : C.Enlargeable b c z)
    (D : C.BasicPair c a y) : False :=
  M.all_chords h A.ends B.ends (D.ends h (by rw [tri_swap]; exact M.acy))
    (M.one_fan_cycle h A.left A.right B.left B.right D)

theorem no_three_broad (L : C.OmittedSet E)
    (A : C.BroadPair a b x) (B : C.BroadPair b c z) (D : C.BroadPair c a y) :
    False := by
  rcases A with A|A <;> rcases B with B|B <;> rcases D with D|D
  · exact M.no_three_basic h L A B D
  · exact M.no_gap_any_chord h L A B D.gap D.ends
  · exact M.spin.no_gap_any_chord h L D A B.gap B.ends
  · exact M.spin.spin.two_enlarged h B D A
  · exact M.spin.spin.no_gap_any_chord h L B D A.gap A.ends
  · exact M.spin.two_enlarged h D A B
  · exact M.two_enlarged h A B D
  · exact M.no_three_two h A.left A.right B.left B.right D.left D.right

end ThreeFrame

namespace PairFrame
variable (M : C.PairFrame E a b c x y) (L : C.OmittedSet E)
include M h hinj L

theorem no_cross_broad (hcx : s(c,x) ∈ G.edgeSet) (hr : C.Tag s(c,x) k)
    (A : C.BroadPair a b x) : False := by
  rcases A with A|A
  · exact M.no_cross_basic h hinj L hcx hr A
  obtain ⟨⟨t,_,ha,hb⟩,hna,hnb,hn⟩ := M.cross_exact h hinj L hcx hr A.right A.left
  rcases A.extra with hm|hm|⟨_,he⟩
  · exact hna hm
  · exact hnb hm
  exact hn (he fun u => (ha u).trans (hb u).symm).1

theorem no_broad_pair (A : C.BroadPair a b x) (B : C.BroadPair a c y) : False := by
  have hn : C.NoCross b c x y := by
    intro r hm he l ht
    rw [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact M.no_cross_broad h hinj L he ht A
    · exact M.swap.no_cross_broad h hinj L he ht B
  obtain ⟨hp,ha⟩ := A.lists h M.abx
  obtain ⟨hq,hb⟩ := B.lists h M.acy
  refine M.no_pair_lists h hn hp.swap hq ?_ ha.second hb.second
  rcases A with A|A
  · rcases B with B|B
    · exact (A.lists h M.abx).swap.adjacent (B.lists h M.acy) L (by rw [Sym2.eq_swap]; exact M.ab)
        M.ac (tri_distinct M.abc).2.1
    · exact adjacentTips_of_two (.inr B.left)
  · exact adjacentTips_of_two (.inl A.left)

end PairFrame
end Tuza.ColorPlan

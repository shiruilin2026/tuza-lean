import Tuza.JoinBoundary
import Tuza.SparseSix

/-! # Chordless cycles with one or more reserve-strong singles -/
namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

include M h hn

theorem reserve_cycle (L : C.OmittedSet E)
    (A : C.ReservedFirst b a x) (B : C.NonbasePair b c z) (D : C.NonbasePair c a y) :
    False := by
  obtain ⟨u3,u4,r3,r4,⟨w3,u2,r2,w2,h32,d32⟩,⟨w4,u5,r5,w5,h45,d45⟩,h34,d34⟩ :=
    M.spin.spin.join_boundary h hn.spin.spin L B D
  obtain ⟨u1,r1,w1,h12,d12⟩ := M.reserve_avoid h hn A w2
  obtain ⟨u0,⟨r0,w0⟩,h01,h05⟩ := A.long.avoid u1 u5
  exact M.no_separated h hn w0.openTip w1 w2 w3 w4 w5 h01 (.of_out w0.2.1)
    h12 d12 h32.symm d32.flip h34 d34 h45 d45 h05.symm (Separate.of_out w0.2.1).flip

theorem reserve_either (L : C.OmittedSet E)
    (A : C.ReservePair a b x) (B : C.NonbasePair b c z) (D : C.NonbasePair c a y) :
    False := by
  rcases A with A|A
  · exact M.swapAB.reserve_cycle h hn.swapAB L A D.flip B.flip
  · exact M.reserve_cycle h hn L A B D

theorem no_nonbase_cycle (L : C.OmittedSet E)
    (A : C.NonbasePair a b x) (B : C.NonbasePair b c z) (D : C.NonbasePair c a y) :
    False := by
  rcases A with A|A
  · rcases B with B|B
    · rcases D with D|D
      · exact M.no_ordinary_cycle h hn L A B D
      · exact M.spin.reserve_either h hn.spin L D (.inl A) (.inl B)
    · exact M.spin.spin.reserve_either h hn.spin.spin L B D (.inl A)
  · exact M.reserve_either h hn L A B D

end Tuza.ColorPlan.ThreeFrame

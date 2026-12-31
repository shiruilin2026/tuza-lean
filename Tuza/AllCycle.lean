import Tuza.ReserveBridge

/-! # Lemma 5.1, completion of the chordless case -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

theorem AllPair.divide (A : C.AllPair a b x) :
    C.StandardPair a b x ∨ C.ReserveData a b x ∨ C.ReserveData b a x := by
  rcases A with A|A|A|A
  · exact .inl (.inl A)
  · exact .inr (.inl A)
  · exact .inr (.inr A)
  · exact .inl (.inr A)

theorem AllPair.partition (A : C.AllPair a b x) :
    C.StandardPair a b x ∨ C.ReservePair a b x := by
  rcases A.divide with A|A|A
  · exact .inl A
  · exact .inr (.inl A.first)
  · exact .inr (.inr A.first)

namespace ThreeFrame
include M h hn
variable (L : C.OmittedSet E)
include L

theorem no_reserve_first (A : C.ReserveData b a x)
    (B : C.AllPair b c z) (D : C.AllPair c a y) : False := by
  rcases B.partition with B|B <;> rcases D.partition with D|D
  · rcases B with B|B
    · rcases D with D|D
      · exact M.reserve_cycle h hn L A.first (.inl B) (.inl D)
      exact M.reserve_after_medium h hn A (.inl B) D
    exact M.reserve_before_medium h hn A B D
  · exact M.reserve_third h hn A.first B D
  · exact M.reserve_second h hn A.first B D
  · exact M.reserve_cycle h hn L A.first (.inr B) (.inr D)

theorem no_all_cycle (hi : C.DistinctInputs) (A : C.AllPair a b x)
    (B : C.AllPair b c z) (D : C.AllPair c a y) : False := by
  rcases A.divide with A'|A'|A'
  · rcases B.divide with B'|B'|B'
    · rcases D.divide with D'|D'|D'
      · exact M.no_standard_cycle h hn hi L A' B' D'
      · exact M.spin.swapAB.no_reserve_first h hn.spin.swapAB L D' B.flip A.flip
      · exact M.spin.no_reserve_first h hn.spin L D' A B
    · exact M.spin.spin.swapAB.no_reserve_first h hn.spin.spin.swapAB L B' A.flip D.flip
    · exact M.spin.spin.no_reserve_first h hn.spin.spin L B' D A
  · exact M.swapAB.no_reserve_first h hn.swapAB L A' D.flip B.flip
  · exact M.no_reserve_first h hn L A' B D

end ThreeFrame
end Tuza.ColorPlan


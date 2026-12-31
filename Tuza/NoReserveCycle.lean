import Tuza.ThreeMedium
import Tuza.ReservedCycle
import Tuza.PairMediumClear

/-! # Chordless frames with no reserve-strong single, or at least two -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

def StandardPair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.OrdinaryPair a b x ∨ C.MediumPair a b x

theorem StandardPair.flip (A : C.StandardPair a b x) : C.StandardPair b a x :=
  A.imp OrdinaryPair.flip MediumPair.flip

include h in
theorem StandardPair.neighbors (A : C.StandardPair a b x) (hs : {tri a b x} ∈ F) :
    ∃ u v, C.HasBasicTip a x u ∧ C.HasBasicTip b x v ∧ u ≠ v := by
  rcases A with A|A|A
  · exact A.basic_neighbors h hs
  · exact A.basic_neighbors
  · obtain ⟨u,v,hu,hv,hn⟩ := A.basic_neighbors
    exact ⟨v,u,hv,hu,hn.symm⟩

include h in
theorem StandardPair.boundary (A : C.StandardPair a b x) (hs : {tri a b x} ∈ F) :
    ∃ u r, C.Boundary a b x u r ∧ r ∉ extended G F := by
  obtain ⟨u,v,⟨r,hr⟩,hv,hn⟩ := A.neighbors h hs
  exact ⟨u,r,hr.boundary hv.option hn,hr.2.1⟩

theorem ReservePair.flip (A : C.ReservePair a b x) : C.ReservePair b a x := Or.symm A

theorem ReservePair.reach (A : C.ReservePair a b x) (hf : IsFeasible (triangles G) F) :
    Two (C.Reach a b x) := by
  rcases A with A|A
  · exact (A.open_two hf).reach A.long.first_two
  · exact A.long.first_two.boundary (A.open_two hf)

namespace ThreeFrame
include M h hn

theorem single_medium (hi : C.DistinctInputs) (L : C.OmittedSet E)
    (A : C.MediumPair a b x) (B : C.OrdinaryPair b c z) (D : C.OrdinaryPair c a y) :
    False := by
  rcases A with A|A
  · exact M.one_medium h hn A hi L B D
  · exact M.swapAB.one_medium h hn.swapAB A hi L D.flip B.flip

theorem no_standard_cycle (hi : C.DistinctInputs) (L : C.OmittedSet E)
    (A : C.StandardPair a b x) (B : C.StandardPair b c z) (D : C.StandardPair c a y) :
    False := by
  rcases A with A|A <;> rcases B with B|B <;> rcases D with D|D
  · exact M.no_ordinary_cycle h hn L A B D
  · exact M.spin.single_medium h hn.spin hi L D A B
  · exact M.spin.spin.single_medium h hn.spin.spin hi L B D A
  · exact M.spin.spin.two_medium h hn.spin.spin hi B D A
  · exact M.single_medium h hn hi L A B D
  · exact M.spin.two_medium h hn.spin hi D A B
  · exact M.two_medium h hn hi A B D
  · exact M.three_medium h hn hi A B D

theorem reserve_close (A : C.ReservedFirst b a x)
    (hp : ∃ u v r s, C.Boundary c b z u r ∧ C.Boundary c a y v s ∧ u ≠ v ∧ C.Separate r s) :
    False := by
  obtain ⟨u3,u4,r3,r4,⟨w3,u2,r2,w2,h32,d32⟩,⟨w4,u5,r5,w5,h45,d45⟩,h34,d34⟩ := hp
  obtain ⟨u1,r1,w1,h12,d12⟩ := M.reserve_avoid h hn A w2
  obtain ⟨u0,⟨r0,w0⟩,h01,h05⟩ := A.long.avoid u1 u5
  exact M.no_separated h hn w0.openTip w1 w2 w3 w4 w5 h01 (.of_out w0.2.1)
    h12 d12 h32.symm d32.flip h34 d34 h45 d45 h05.symm (Separate.of_out w0.2.1).flip

theorem reserve_second (A : C.ReservedFirst b a x)
    (B : C.ReservePair b c z) (D : C.StandardPair c a y) : False := by
  obtain ⟨v,s,hv,hs⟩ := D.boundary h (by rw [tri_swap]; exact M.acy)
  obtain ⟨u,⟨r,hu⟩,hne⟩ := (B.flip.reach h.feasible).avoid v
  exact M.reserve_close h hn A ⟨u,v,r,s,hu,hv,hne,(Separate.of_out hs).flip⟩

theorem reserve_third (A : C.ReservedFirst b a x)
    (B : C.StandardPair b c z) (D : C.ReservePair c a y) : False := by
  obtain ⟨u,r,hu,hr⟩ := B.flip.boundary h (by rw [tri_swap]; exact M.bcz)
  obtain ⟨v,⟨s,hv⟩,hne⟩ := (D.reach h.feasible).avoid u
  exact M.reserve_close h hn A ⟨u,v,r,s,hu,hv,hne.symm,.of_out hr⟩

end ThreeFrame
end Tuza.ColorPlan


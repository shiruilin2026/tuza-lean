import Tuza.OrdinaryWide
import Tuza.ScarceReduction
import Tuza.ThirdLists
import Tuza.MultipleBills
import Tuza.LateDuo

/-! # Exhaustive initial partition of weak singles (§22) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {p q t d : Sym2 V}

inductive WeakCase (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop where
  | common : C.Overlapping S → C.WeakCase S
  | ordinary : C.Designations S → C.WeakCase S
  | scarce {e f g : Sym2 V} : C.Scarce S e f g → C.ScarceCase S e f g → C.WeakCase S
  | three {e f g k l : Sym2 V} : C.TripleOne S e f g k l → C.WeakCase S
  | two {e f g k l : Sym2 V} : C.ShortDuo S e f g k l → C.WeakCase S
  | third {e f g k p d t : Sym2 V} : C.ThirdGrowth S e f g k → C.SideBase S e g p d t →
      t ∉ extended G F → C.fullTriangles g = {{g,p,t}} → C.WeakCase S
  | multiple {u v x : V} : S = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.WeakCase S
  | short {e f g k p : Sym2 V} : C.ThirdGrowth S e f g k → C.fullTriangles g = ∅ →
      (C.baseTriangles f).card ≤ 1 → C.Primary f p k →
      C.OrdinarySpoke p ∨ SinglePartner F S {f,p,k} → C.WeakCase S

namespace OrderedLists
variable (D : C.OrderedLists a x y)
include D h

theorem small_case (he : C.basicSize s(x,y) = 1) (hf : C.basicSize s(a,x) = 1) :
    C.WeakCase (tri a x y) := by
  have hn := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  have e : s(x,y) ∈ tri a x y := by simp [tri]
  have f : s(a,x) ∈ tri a x y := by simp [tri]
  have g := tip_edge a x y
  have ef : s(x,y) ≠ s(a,x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have eg : s(x,y) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have fg : s(a,x) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hh := D.short
  rcases (by omega : C.basicSize s(a,y) = 0 ∨ C.basicSize s(a,y) = 1) with hh|hh
  · obtain ⟨_,_,A⟩ := ShortDuo.of_counts D.single e f g ef eg fg he hf hh
    exact .two A
  obtain ⟨_,_,A|A|A⟩ := TripleOne.of_counts h D.single e f g ef eg fg he hf hh <;>
    exact .three A

theorem one_short (he : 2 ≤ C.basicSize s(x,y)) (hf : C.basicSize s(a,x) = 1)
    (hg : C.basicSize s(a,y) = 0) : C.WeakCase (tri a x y) := by
  have ha : tri a x y = tri y x a := by rw [tri_rotate,tri_swap x y a]
  have hs : {tri y x a} ∈ F := ha ▸ D.single
  have he' : 2 ≤ (C.basicTriangles s(y,x)).card := by rw [Sym2.eq_swap]; exact he
  have hf' : (C.basicTriangles s(x,a)).card = 1 := by rw [Sym2.eq_swap]; exact hf
  have hg' : C.basicTriangles s(y,a) = ∅ := by rw [Sym2.eq_swap]; exact card_eq_zero.mp hg
  obtain ⟨k,A⟩ := ThirdGrowth.of_lengths h hs he' hf' hg' D.not_strong
  rw [← ha,Sym2.eq_swap (a := y) (b := x),Sym2.eq_swap (a := x) (b := a),
    Sym2.eq_swap (a := y) (b := a)] at A
  by_cases hx : (C.fullTriangles s(a,y)).Nonempty
  · obtain ⟨T,hT⟩ := hx
    obtain ⟨p,d,t,B,ho,_⟩ := A.from_third h hT
    exact .third A B ho (A.singleton h B)
  have hx' := not_nonempty_iff_eq_empty.mp hx
  by_cases hb : 2 ≤ (C.baseTriangles s(a,x)).card
  · exact .multiple (tri_swap_last a x y) ⟨by rw [tri_swap_last]; exact D.single,
      card_eq_zero.mp hg,hf,he',hb,D.not_strong⟩ hx'
  obtain ⟨p,B⟩ := A.basic.primary
  exact .short A hx' (by omega) B (B.other h A.single A.second)

include hi in
theorem partition : C.WeakCase (tri a x y) := by
  have hl := D.long
  have hs := D.short
  by_cases hm : C.basicSize s(a,x) = 0
  · obtain ⟨_,_,_,A,B⟩ := D.scarce_cases h hi hm
    exact .scarce A B
  by_cases he : 2 ≤ C.basicSize s(x,y)
  case neg => exact D.small_case h (by omega) (by omega)
  by_cases hw : 2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y)
  · exact (D.large h hi he hw).elim WeakCase.common WeakCase.ordinary
  exact D.one_short h he (by omega) (by omega)

end OrderedLists

include h hi in
theorem Weak.partition (D : C.Weak S) : C.WeakCase S := by
  obtain ⟨a,x,y,he,E⟩ := D.ordered h
  rw [he]
  exact E.partition h hi

end
end Tuza.ColorPlan

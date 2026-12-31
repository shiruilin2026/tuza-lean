import Tuza.MediumSides

/-! # Two medium singles and one ordinary strong single or fan -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

def MediumPair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.MediumFirst a b x ∨ C.MediumFirst b a x

theorem MediumPair.flip (A : C.MediumPair a b x) : C.MediumPair b a x := Or.symm A

theorem MediumPair.weak (A : C.MediumPair a b x) : C.WeakBasic a b x := by
  rcases A with A|A
  · exact A.weak
  · exact A.weak.flip

theorem WeakBasic.path_after_long (B : C.WeakBasic b c z)
    (ha : ∃ u, C.HasBasicTip a x u) (hl : Three (C.HasBasicTip b x)) :
    PathFour (C.HasBasicTip a x) (C.HasBasicTip b x)
      (C.HasBasicTip b z) (C.HasBasicTip c z) := by
  obtain ⟨u,hu⟩ := ha
  have hp : ∃ v w, C.HasBasicTip b z v ∧ C.HasBasicTip c z w ∧ v ≠ w := by
    rcases B with ⟨⟨v,hv⟩,hr⟩|⟨hl,⟨w,hw⟩⟩
    · obtain ⟨w,hw,hne⟩ := hr.avoid v
      exact ⟨v,w,hv,hw,hne.symm⟩
    obtain ⟨v,hv,hne⟩ := hl.avoid w
    exact ⟨v,w,hv,hw,hne⟩
  obtain ⟨v,w,hv,hw,hvw⟩ := hp
  obtain ⟨t,ht,htu,htv⟩ := hl.avoid u v
  exact ⟨u,t,v,w,hu,ht,hv,hw,htu.symm,htv,hvw⟩

namespace ThreeFrame
include M h hn

theorem medium_either_clear (A : C.MediumPair a b x)
    (hp : PathFour (C.HasBasicTip b z) (C.HasBasicTip c z)
      (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  rcases A with A|A
  · exact M.medium_clear h hn A hp
  · exact M.swapAB.medium_clear h hn.swapAB A hp.flip

/-- Use the full short list at the medium whose short demand is
not consecutive to the ordinary marked demand. -/
theorem two_medium_mark (hi : C.DistinctInputs) (A : C.MediumPair a b x)
    (B : C.MediumPair b c z) (D : C.MarkPair c a y) : False := by
  have hD := D.two h (by rw [tri_swap]; exact M.acy)
  rcases A with A|A
  · rcases B with B|B
    · exact M.spin.spin.far_two h hn.spin.spin hi B hD A.weak
    rcases D with ⟨hb,⟨_,hm⟩,hl⟩|⟨hb,⟨_,hm⟩,hl⟩
    · obtain ⟨_,_,hr,hw⟩ := hm.tip
      exact M.near_mark_choice h hn hi A B.weak.flip hw hr hb hl
    · obtain ⟨_,_,hr,hw⟩ := hm.tip
      exact M.spin.spin.swapAB.near_mark_choice h hn.spin.spin.swapAB hi B A.weak.flip hw hr hb hl
  exact M.swapAB.far_two h hn.swapAB hi A hD.flip B.weak.flip

theorem two_medium (hi : C.DistinctInputs) (A : C.MediumPair a b x) (B : C.MediumPair b c z)
    (D : C.OrdinaryPair c a y) : False := by
  rcases D with (D|D)|D
  · rcases D with ⟨hp,hq,_⟩|⟨_,ht,hl⟩|⟨_,ht,hl⟩
    · exact M.medium_either_clear h hn A (WeakPair.path B.weak hp hq)
    · exact M.spin.spin.medium_either_clear h hn.spin.spin B
        (A.weak.path_after_long ⟨_,(ht _).mpr rfl⟩ hl)
    · exact M.medium_either_clear h hn A
        (B.weak.flip.path_after_long ⟨_,(ht _).mpr rfl⟩ hl).flip
  · exact M.medium_either_clear h hn A (WeakPair.path B.weak D.left D.right)
  exact M.two_medium_mark h hn hi A B D

end ThreeFrame
end Tuza.ColorPlan

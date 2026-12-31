import Tuza.FullCycle
import Tuza.PairCrossMarks
import Tuza.BasicOmissions

/-! # Ordinary strong singles with two nontrivial basic lists (§4–5)

The two exceptions at lengths 2,2 matter for different reasons.
One extra option clears a gap between fans. If the two lists coincide,
a base on just one side would not exclude a loose cross pair.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure Enlargeable (C : ColorPlan G F) (a b x : V) : Prop where
  left : Two (C.HasBasicTip a x)
  right : Two (C.HasBasicTip b x)
  extra : (∃ i, C.MarkedReserve s(a,x) i) ∨ (∃ i, C.MarkedReserve s(b,x) i) ∨
    (((∃ k, C.BaseKey s(a,x) k) ∨ ∃ k, C.BaseKey s(b,x) k) ∧
    ((∀ t, C.HasBasicTip a x t ↔ C.HasBasicTip b x t) →
      (∃ k, C.BaseKey s(a,x) k) ∧ ∃ k, C.BaseKey s(b,x) k))

theorem Enlargeable.flip (A : C.Enlargeable a b x) : C.Enlargeable b a x := by
  refine ⟨A.right,A.left,?_⟩
  rcases A.extra with hm|hm|⟨hs,he⟩
  · exact .inr (.inl hm)
  · exact .inl hm
  exact .inr (.inr ⟨hs.symm,fun hh => (he (fun t => (hh t).symm)).symm⟩)

theorem Enlargeable.gap (A : C.Enlargeable a b x) : C.OrdinaryGap a b x := by
  rcases A.extra with hm|hm|⟨hs,_⟩
  · obtain ⟨u,_,hu,_,_⟩ := A.left
    exact .inr (.inl ⟨⟨u,hu⟩,hm,A.right⟩)
  · obtain ⟨u,_,hu,_,_⟩ := A.right
    exact .inr (.inr ⟨⟨u,hu⟩,hm,A.left⟩)
  exact .inl ⟨A.left,A.right,.inr (.inr hs)⟩

def BroadPair (C : ColorPlan G F) (a b x : V) : Prop :=
  C.BasicPair a b x ∨ C.Enlargeable a b x

theorem BroadPair.flip (A : C.BroadPair a b x) : C.BroadPair b a x :=
  A.imp BasicPair.flip Enlargeable.flip

theorem Enlargeable.ends (A : C.Enlargeable a b x) : C.EndLists a b x :=
  .both A.left A.right

theorem BroadPair.lists (A : C.BroadPair a b x) (ho : IsOptimal (triangles G) F)
    (hs : {tri a b x} ∈ F) : ListPair (C.HasBasicTip a x) (C.HasBasicTip b x) ∧
    C.EndLists a b x := by
  rcases A with A|A
  · exact ⟨(A.lists ho hs).lists,A.ends ho hs⟩
  · exact ⟨.ordinary A.left A.right,A.ends⟩

end Tuza.ColorPlan

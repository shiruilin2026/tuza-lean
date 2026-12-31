import Tuza.ProviderLengths
import Tuza.ThirdDifferent

/-! # The two different third reds need only two tests on the long demand -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}



open BlockKit.OfferedPart

def Provide (i : Fin (singleCount F)) :=
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 145/2 ∧
      (∀ σ c T, X.Gives i T → ¬K.secured false σ c T → ¬Disjoint T (Y false σ c)) ∧
      (∀ b σ c T e k, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) → ∃ a ∈ releasedEdges C, a ∈ T)

include h hi


theorem provide_different (A : C.ThirdGrowth (X.entry i) e f g r)
    (H : C.SideBase (X.entry i) e g a d t) (ho : t ∉ extended G F) (hn : t ≠ r) :
    X.Provide K i := by
  have h₁ := C.single_edge_blue h.feasible A.single A.first
  have h₂ := C.single_edge_blue h.feasible A.single A.second
  obtain ⟨B,J,_⟩ := A.two_long h H ho hn
  obtain ⟨p,R⟩ := B.primary
  obtain ⟨q,U⟩ := J.primary
  obtain ⟨v,W⟩ := A.basic.primary
  have F₁ := BlockKit.OfferedPart.two (K := K) h₁ R.trial.blue U.trial.blue
    R.triangle U.triangle (.inl R.outer) (.inl U.outer) h.feasible
  obtain ⟨Y,hy,_,hw⟩ := (F₁.pair (heads W.triangle h₂ W.trial.blue)).pair
    (tails W.triangle h₂ W.trial.blue)

  have covered (b σ c T n k) (I : C.Incidence (X.entry i) T n k)
      (hs : ¬K.secured b σ c T) (hc : Disjoint T (Y b σ c)) :
      T ∉ C.basicTriangles n := by
    have hz := hw b σ c T hs hc
    intro ht
    rcases A.location h I.2.2.1 with rfl|rfl|rfl
    · exact hz (.inl (.inl (A.long_basic h H ho hn R U ht)))
    · cases b
      · exact hz (.inr ⟨rfl,A.short_basic W ht⟩)
      exact hz (.inl (.inr ⟨rfl,A.short_basic W ht⟩))
    obtain ⟨ht,p,hp,l,hl,rfl⟩ := C.mem_basicTriangles.mp ht
    exact A.empty _ ⟨hl,p,hp,ht⟩
  refine ⟨Y,hy.trans (by norm_num),?_,?_⟩
  · rintro σ c T ⟨n,k,I,hk,_⟩ hs hc
    exact covered _ _ _ _ _ _ I hs hc (I.basic hk)
  intro b σ c T n k I _ hs hc
  have ht := mem_sdiff.mpr ⟨I.full,covered _ _ _ _ _ _ I hs hc⟩
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · obtain ⟨_,_,_,J,_,rfl⟩ := A.extra h hi H ho (.inl rfl) (fun _ => hn) ht
    exact released_hit J.member
  · obtain ⟨_,_,_,J,rfl⟩ := A.actual_short ht
    exact released_hit J.member
  obtain ⟨_,_,_,J,_,rfl⟩ := A.from_third h I.full
  exact released_hit J.member

end
end Tuza.ColorPlan.RegularIndex

import Tuza.UnsharedFineRefund

/-! # The dispensable contact of a long provider incurs only the tails charge -/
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

def MaxProvide (i : Fin (singleCount F)) :=
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 69 ∧
      (∀ σ c T, X.Gives i T → ¬K.secured false σ c T → ¬Disjoint T (Y false σ c)) ∧
      (∀ b σ c T e k, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) → ∃ a ∈ releasedEdges C, a ∈ T)

private theorem max_offer (T : Edges V) (A : C.Primary e p r) (he : e ∈ C.blue) :
    K.OfferedPart (fun b U => U = {e,p,r} ∧ (b = false ∨ U ≠ T))
      (if ({e,p,r} : Edges V) = T then 11 else 29) 4 := by
  have h₁ := tails (K := K) A.triangle he A.trial.blue
  by_cases ht : ({e,p,r} : Edges V) = T
  · rw [ite_eq_left ht]
    obtain ⟨Y,hy,hl,hY⟩ := h₁
    refine ⟨Y,hy,?_,?_⟩
    · intro σ
      exact (hl σ).mono (by decide)
    rintro b σ c U hs hh ⟨rfl,hb⟩
    exact hY b σ c _ hs hh ⟨hb.resolve_right (fun hn => hn ht),rfl⟩
  rw [ite_eq_right ht]
  obtain ⟨Y,hy,hl,hY⟩ := h₁.pair (heads A.triangle he A.trial.blue)
  refine ⟨Y,hy.trans (by norm_num),hl,?_⟩
  rintro b σ c U hs hh ⟨rfl,_⟩
  cases b
  · exact hY false σ c _ hs hh (.inl ⟨rfl,rfl⟩)
  exact hY true σ c _ hs hh (.inr ⟨rfl,rfl⟩)

include h hi


theorem max_different (hu : i ∈ X.givers) (A : C.ThirdGrowth (X.entry i) e f g r)
    (H : C.SideBase (X.entry i) e g a d t) (ho : t ∉ extended G F) (hn : t ≠ r) :
    X.MaxProvide K i := by
  have h₁ := C.single_edge_blue h.feasible A.single A.first
  have h₂ := C.single_edge_blue h.feasible A.single A.second
  obtain ⟨B,J,_⟩ := A.two_long h H ho hn
  obtain ⟨p,R⟩ := B.primary
  obtain ⟨q,U⟩ := J.primary
  obtain ⟨v,W⟩ := A.basic.primary
  have locations {T n} (he : n ∈ X.entry i) (ht : T ∈ C.basicTriangles n) :
      T = {e,p,r} ∨ T = {e,q,t} ∨ T = {f,v,r} := by
    rcases A.location h he with rfl|rfl|rfl
    · exact (A.long_basic h H ho hn R U ht).elim Or.inl (fun hx => .inr (.inl hx))
    · exact .inr (.inr (A.short_basic W ht))
    obtain ⟨hT,p,hp,l,hl,rfl⟩ := C.mem_basicTriangles.mp ht
    exact False.elim (A.empty _ ⟨hl,p,hp,hT⟩)
  obtain ⟨_,_,T,n,k,I,hk,hd⟩ := mem_filter.mp hu
  obtain ⟨Y,hy,_,hw⟩ := (max_offer K T R h₁).pair
    ((max_offer K T U h₁).pair (max_offer K T W h₂))
  have covered (b σ c V' n k) (I : C.Incidence (X.entry i) V' n k)
      (hs : ¬K.secured b σ c V') (hc : Disjoint V' (Y b σ c))
      (hb : b = false ∨ V' ≠ T) : V' ∉ C.basicTriangles n := by
    intro ht
    apply hw b σ c V' hs hc
    rcases locations I.2.2.1 ht with hT|hT|hT
    · exact .inl ⟨hT,hb⟩
    · exact .inr (.inl ⟨hT,hb⟩)
    exact .inr (.inr ⟨hT,hb⟩)
  refine ⟨Y,hy.trans ?_,?_,?_⟩
  · have hx := locations I.2.2.1 (I.basic hk)
    rcases hx with rfl|rfl|rfl <;> simp only [↓reduceIte] <;> split_ifs <;> norm_num
  · rintro σ c T ⟨n,k,I,hk,_⟩ hs hc
    exact covered _ _ _ _ _ _ I hs hc (.inl rfl) (I.basic hk)
  intro b σ c V' n k I hn' hs hc
  have ht := mem_sdiff.mpr ⟨I.full,covered _ _ _ _ _ _ I hs hc (.inr (fun he => hn' (he.symm ▸ hd)))⟩
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · obtain ⟨_,_,_,J,_,rfl⟩ := A.extra h hi H ho (.inl rfl) (fun _ => hn) ht
    exact released_hit J.member
  · obtain ⟨_,_,_,J,rfl⟩ := A.actual_short ht
    exact released_hit J.member
  obtain ⟨_,_,_,J,_,rfl⟩ := A.from_third h I.full
  exact released_hit J.member

end
end Tuza.ColorPlan.RegularIndex

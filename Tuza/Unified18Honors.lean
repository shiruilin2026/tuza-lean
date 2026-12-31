import Tuza.Unified18Price

/-! # All ordinary claims, short receipts and paid D′ contacts are served -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut WeakBatch
namespace RegularIndex
variable (X : C.RegularIndex) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (K : C.BlockKit) {O : Finset (Edges V)} (L : C.KLabels O)
    (M : ShortGrouping O L.red L.spoke) (Y : C.ScarceTable)
    (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i))
    {ι : Type*} [Fintype ι] (Z : ι → C.Short19Request) (E : C.PrimeBatch J)

variable (B : Y.Shared h L M ∅ X P (Y.inbox19 Z) K)
    {A : C.TicketSheet (B.batch.Line J (X.Stubs U R))}
    (S : B.batch.Schema h E (X.stub U R) A)

/-- Actual obligations in addition to the original routing claim list. -/
def withPrimePairs (E : C.PrimeBatch J) (H : Claim V) : Claim V :=
  fun b c T => H b c T ∨ (∃ i, E.contact i = T) ∨ T ∈ E.pairs

include S
theorem unified_honors (hB : B.BasicTail) (G' : Order V → C.MarkBuy)
    (hs : ∀ π b σ c, B.batch.shared h A A.plain (blank C) π b σ c ⊆ G' π b σ c)
    (hu : ∀ π b σ c k, (X.stub U R k).required b c →
      ¬Disjoint (X.stub U R k).contact (G' π b σ c))
    (hq : ∀ π b σ c i, E.request i ∈ E.pairs →
      ¬K.secured b σ c (E.request i) → ¬Disjoint (E.request i) (G' π b σ c))
    (hc : ∀ π b σ c i, ¬K.secured b σ c (E.contact i) →
      ¬Disjoint (E.contact i) (G' π b σ c)) :
    ∀ π, Honors K (G' π) (withPrimePairs E (withReceipts Z (X.claimList U R))) := by
  intro π b σ c T hh hn hd
  rcases hh with hh|⟨i,rfl⟩|ht
  case inr.inl => exact hc π b σ c i hn hd
  case inr.inr =>
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact hq π b σ c j ht hn hd
  rcases hh with hh|⟨j,rfl⟩
  case inr =>
    have I := (Z j).opposite h.feasible
    have hdis := hd.mono_right (hs π b σ c)
    cases b
    · exact hB.hit A A.plain (blank C) π σ c (Z j).dest I ((Z j).basic h.feasible) hn hdis
    exact B.batch.shared_head h A A.plain (blank C) S.light π σ c (Z j).dest I
      (fun _ _ => ScarceRate.receives _ _ _ _ _ _ _ _ (Y.listed19 Z j)) hn hdis
  rcases hh with ⟨rfl,a,e,k,I,hb⟩|⟨i,hi,j,rfl,hj⟩
  · exact hB.hit A A.plain (blank C) π σ c a I hb hn (hd.mono_right (hs π false σ c))
  exact hu π b σ c ⟨⟨i,hi⟩,j⟩ hj hd

end RegularIndex

end
end Tuza.ColorPlan


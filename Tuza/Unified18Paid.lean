import Tuza.Unified18Long

/-! # Full protection at every D′ single with its long demand charged -/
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
include h hi
set_option maxHeartbeats 630000 in
theorem care_prime_singles (hY : Y.normalized) (H : X.OrdinaryStubs U R)
    (ho : ∀ i ∈ U, X.entry i ∉ C.scarceSites)
    (he : ∀ j, E.single j ∉ C.scarceSites)
    (ha : ∀ j, ∀ i ∈ U, E.single j ≠ X.entry i)
    (hq : ∀ i ∈ E.singlesLeft, ∃ j, (Z j).contact = E.request i)
    (hd : ∀ T ∈ O, ∀ z, T ≠ X.single z) :
    ∃ (A : Order V → C.MarkBuy) (t : Order V → C.MarkTally) (τ : J → ℚ),
      (∀ π, C.MarkBound (A π) (t π) 21 (packingNumber G + 3 * E.pairs.card + Fintype.card J)) ∧
      (∀ i, τ i = 43/4 ∨ τ i = 12) ∧
      (𝔼 π, C.tallyWeight (t π)) + ((∑ i ∈ E.singlesLeft, τ i : ℚ) : ℝ) +
        X.totalOrders P (Y.orders X (Y.inbox19 Z) h.feasible) +
        (∑ T ∈ O, L.budget (Y.enlarged L M ∅ (Y.inbox19 Z)) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * O.card + (∑ j, Y.debit19 Z j) +
            (∑ i ∈ U, ((R i).fee : ℝ)) + 86 * Fintype.card J ∧
      (∀ π, Honors K (A π) (withPrimePairs E (withReceipts Z (X.claimList U R)))) ∧
      (∀ π b σ c i T e k, C.Incidence (E.single i) T e k → ¬K.secured b σ c T →
        ¬Disjoint T (A π b σ c)) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule O π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X (Y.inbox19 Z) h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ (Y.inbox19 Z)) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨A,t,τ,hb,hτ,hw,hc,hH,hT⟩ :=
    X.care_prime_receipts h hi P K L M Y U R Z E hY H ho he ha hd
  refine ⟨fun π b σ c => A π b σ c ∪ E.longs b σ c,
    fun π b σ c => t π b σ c + E.longTally b σ c,τ,
    fun π => (hb π).union E.long_bound,hτ,?_,?_,?_,?_,?_⟩
  · simp only [C.tally_add,expect_add_distrib,Fintype.expect_const,E.long_cost h]
    linarith only [hw]
  · exact fun π b σ c T h' hn hg => hc π b σ c T h' hn (hg.mono_right subset_union_left)
  · intro π b σ c i T e k I hn hg
    apply hc π b σ c T _ hn (hg.mono_right subset_union_left)
    rcases E.long_or_short i I hn (hg.mono_right subset_union_right) with rfl|rfl
    · by_cases hh : E.request i ∈ E.pairs
      · exact .inr (.inr hh)
      exact .inl (.inr (hq i (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    exact .inr (.inl ⟨i,rfl⟩)
  · exact fun π σ c a W e k I hnd hn hg =>
      hH π σ c a W e k I hnd hn (hg.mono_right subset_union_left)
  exact fun π σ c a W e k I hnd hn hg =>
    hT π σ c a W e k I hnd hn (hg.mono_right subset_union_left)

end RegularIndex

end
end Tuza.ColorPlan


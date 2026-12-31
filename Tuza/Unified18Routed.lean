import Tuza.Unified18Route

/-! # D′ settlement at 86 with actual scarce receipts and paired arms -/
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

variable (he : ∀ i, E.single i ∉ C.scarceSites)
    (d : E.singlesLeft → C.scarceSites)
    (hm : ∀ i : E.singlesLeft, ¬Disjoint (E.request i) (d i).val)
include h hi
set_option maxHeartbeats 630000 in
theorem care_prime_routed (hY : Y.normalized) (H : X.OrdinaryStubs U R)
    (ho : ∀ i ∈ U, X.entry i ∉ C.scarceSites)
    (ha : ∀ j, ∀ i ∈ U, E.single j ≠ X.entry i)
    (hf : ∀ i, Y.rate (d i) = .C4 →
      2 ≤ (ScarceTable.labels19 (mixedInbox h Z E he d hm) (d i)).card)
    (hd : ∀ T ∈ O, ∀ z, T ≠ X.single z) :
    ∃ (A : Order V → C.MarkBuy) (t : Order V → C.MarkTally),
      (∀ π, C.MarkBound (A π) (t π) 21 (packingNumber G + 3 * E.pairs.card + Fintype.card J)) ∧
      (𝔼 π, C.tallyWeight (t π)) +
        X.totalOrders P (Y.orders X (Y.inbox19 (mixedInbox h Z E he d hm)) h.feasible) +
        (∑ T ∈ O, L.budget (Y.enlarged L M ∅ (Y.inbox19 (mixedInbox h Z E he d hm))) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * O.card + (∑ j : ι, Y.debit19 (mixedInbox h Z E he d hm) (.inl j)) +
            (∑ i ∈ U, ((R i).fee : ℝ)) + 86 * Fintype.card J ∧
      (∀ π, Honors K (A π) (withPrimePairs E (withReceipts (mixedInbox h Z E he d hm) (X.claimList U R)))) ∧
      (∀ π b σ c i T e k, C.Incidence (E.single i) T e k → ¬K.secured b σ c T →
        ¬Disjoint T (A π b σ c)) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule O π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X (Y.inbox19 (mixedInbox h Z E he d hm)) h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ (Y.inbox19 (mixedInbox h Z E he d hm))) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨A,t,τ,hb,hτ,hw,hc,hi',hH,hT⟩ :=
    X.care_prime_singles h hi P K L M Y U R (mixedInbox h Z E he d hm) E
      hY H ho he ha (mixed_listed h Z E he d hm) hd
  refine ⟨A,t,hb,?_,hc,hi',hH,hT⟩
  linarith only [hw,mixed_debit h Y Z E he d hm τ hτ hf]

end RegularIndex

end
end Tuza.ColorPlan


import Tuza.Unified18Honors

/-! # Joint receipts with the full weak batch, using §18 and §§19–20 -/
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

/- A single service for the real weak batch, the ordinary sites, an
arbitrary indexed family of receipts and all D′ pairs. Unpaired users
keep their tariff on the left of the inequality. -/
include h hi
set_option maxHeartbeats 630000 in
theorem care_prime_receipts (hY : Y.normalized) (H : X.OrdinaryStubs U R)
    (ho : ∀ i ∈ U, X.entry i ∉ C.scarceSites)
    (he : ∀ j, E.single j ∉ C.scarceSites)
    (ha : ∀ j, ∀ i ∈ U, E.single j ≠ X.entry i)
    (hd : ∀ T ∈ O, ∀ z, T ≠ X.single z) :
    ∃ (A : Order V → C.MarkBuy) (t : Order V → C.MarkTally) (τ : J → ℚ),
      (∀ π, C.MarkBound (A π) (t π) 21 (packingNumber G + 3 * E.pairs.card)) ∧
      (∀ i, τ i = 43/4 ∨ τ i = 12) ∧
      (𝔼 π, C.tallyWeight (t π)) + ((∑ i ∈ E.singlesLeft, τ i : ℚ) : ℝ) +
        X.totalOrders P (Y.orders X (Y.inbox19 Z) h.feasible) +
        (∑ T ∈ O, L.budget (Y.enlarged L M ∅ (Y.inbox19 Z)) T) ≤
          86 * C.scarceSites.card + 14 * C.release.card + 86 * O.card + (∑ j, Y.debit19 Z j) +
            (∑ i ∈ U, ((R i).fee : ℝ)) + 28 * Fintype.card J ∧
      (∀ π, Honors K (A π) (withPrimePairs E (withReceipts Z (X.claimList U R)))) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured true σ c W →
        Disjoint W (A π true σ c) →
        ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin a.val T e p k ∧ W = {e,p,k} ∧
          X.priorityRule O π a.val e p k ∧ ¬ C.Dispensable T W ∧
          (∀ z, T = X.single z → ∀ w, e ∈ (Y.orders X (Y.inbox19 Z) h.feasible w z p).active true) ∧
          ∀ ρ, ¬ L.referral M (Y.enlarged L M ∅ (Y.inbox19 Z)) ρ true T W p) ∧
      (∀ π σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured false σ c W → ¬ Disjoint W (A π false σ c)) := by
  obtain ⟨B,hB⟩ := Y.external_tail h hi L M ∅ X P (Y.inbox19 Z) K hd hY (Y.valid19 Z h.feasible)
  obtain ⟨A,S⟩ := X.unified_stubs h B.batch U R E H ho he ha
  obtain ⟨G',t,ht,hw,hs,hu,hq,hc⟩ := S.service
  refine ⟨G',t,fun i => A.unpairedRate (B.batch.loc (X.Stubs U R) i),ht,
    fun _ => A.unpaired_bounds _,?_,?_,?_,?_⟩
  · have hp := X.unified_price h P K L M Y U R Z E B S
    exact (add_le_add (add_le_add hw le_rfl) le_rfl).trans hp
  · exact X.unified_honors h P K L M Y U R Z E B S hB G' hs hu hq hc
  · intro π σ c a W e k I hnd hn hg
    have hk' := hg.mono_right (hs π true σ c)
    obtain ⟨rfl,hk,T,p,ht,J,rfl,hT,ho'⟩ :=
      Y.head_boundary h hi L M ∅ X P (Y.inbox19 Z) (π := π)
        (fun j _ _ _ H hn hm => B.batch.shared_head h A A.plain (blank C) S.light π σ c j H hn hm)
        a I hn hk'
    refine ⟨T,p,ht,J,rfl,X.order_rule19 h hi P L M Y Z a J hnd hk ho',hT,?_,
      fun ρ => Y.no_referral h hi L M ∅ X P (Y.inbox19 Z) a ρ J ho'⟩
    rintro z rfl w
    exact Y.order_regular h hi L M ∅ X P (Y.inbox19 Z) a J ho' w
  intro π σ c a W e k I hnd hn hg
  exact B.batch.shared_tail h A A.plain (blank C) π σ c a I hnd hn
    (hg.mono_right (hs π false σ c))

end RegularIndex

end
end Tuza.ColorPlan


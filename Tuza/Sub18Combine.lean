import Tuza.Sub18Inbox

/-! # Reattach all exceptional sites with the prior service and its local count intact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def Covers (K : C.BlockKit) (U : C.MarkBuy) (T : Edges V) :=
  ∀ b σ c, ¬K.secured b σ c T → ¬Disjoint T (U b σ c)

def CoversAt (K : C.BlockKit) (U : C.MarkBuy) (S : Edges V) :=
  ∀ T e k, C.Incidence S T e k → Covers (K := K) U T

/- The compensating purchases need the light user's independent service
only on coincidences. The remaining inbox has exactly the original labels
elsewhere. Each replacement costs at most 189.5 out of 192.75, including
the long crossing, the light, the released base and the weak site. -/
set_option maxHeartbeats 500000 in
theorem reattach {U : C.MarkBuy} {t : C.MarkTally} {r : ℕ} {n : ℝ}
    (hi : C.DistinctInputs) (hl : C.MarkBound U t r n) (hs : H.support U)
    (hr : ∀ j, Covers (K := K) U (H.remaining j).contact)
    (hp : ∀ j, CoversAt (K := K) U (H.rest.single j)) :
    ∃ (W : C.MarkBuy) (q : C.MarkTally),
      C.MarkBound W q (max r 21) (n + 3 * H.bad.card) ∧
      C.tallyWeight q + 13/4 * H.bad.card ≤ C.tallyWeight t +
        14 * H.bases.card + 86 * H.recipients.card +
          (86 + 27/4) * H.senders.card ∧
      (∀ b σ c, U b σ c ⊆ W b σ c) ∧ H.served W ∧
      (∀ j, Covers (K := K) W (H.inbox j).contact) ∧
      ∀ j, CoversAt (K := K) W (E.single j) := by
  obtain ⟨W,q,hb,hw,hU,hc,hq⟩ := H.extend hi hl hs
  refine ⟨W,q,hb,?_,hU,hc,?_,?_⟩
  · rw [H.counts.1,H.counts.2.1,H.counts.2.2]
    linarith only [hw,H.cap]
  · intro j b σ c hn
    by_cases hj : j ∈ H.ordinary
    · exact fun hd => hr ⟨j,hj⟩ b σ c hn (hd.mono_right (hU b σ c))
    exact H.handled hc j hj hn
  intro j T e k I' b σ c hn
  by_cases hj : j ∈ H.senders
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hq b σ c ⟨i,hi⟩ T e k I' hn
  exact fun hd => hp ⟨j,mem_compl.mpr hj⟩ T e k I' b σ c hn (hd.mono_right (hU b σ c))

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan


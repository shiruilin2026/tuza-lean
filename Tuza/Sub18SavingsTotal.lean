import Tuza.Sub18Combine

/-! # Exact combined cost cap for the fresh and coincident cases -/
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

def coincident := univ.filter fun i : H.bad => (H.light i).a = (H.pair i).y

theorem due_eq :
    H.due = 263/2 * H.bad.card - 9/2 * H.coincident.card := by
  have hh (i : H.bad) : H.rate i = 263/2 -
      (if (H.light i).a = (H.pair i).y then (9/2:ℝ) else 0) := by
    unfold rate
    split
    · rename_i he
      rw [he,Substitution.cost_same]
      norm_num
    rename_i he
    rw [Substitution.cost_fresh he]
    norm_num
  unfold due coincident
  simp_rw [hh]
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem exact_cap :
    58 * H.bad.card + H.due + 13/4 * H.bad.card + 9/2 * H.coincident.card =
      14 * H.bases.card + 86 * H.recipients.card + (86 + 27/4 : ℝ) * H.senders.card := by
  rw [H.counts.1,H.counts.2.1,H.counts.2.2,H.due_eq]
  ring

theorem no_coincidence (hc : H.coincident = ∅) (U : C.MarkBuy) : H.support U := by
  intro i hi
  have hh : i ∈ H.coincident := mem_filter.mpr ⟨mem_univ _,hi⟩
  exact (notMem_empty _ (hc ▸ hh)).elim

set_option maxHeartbeats 500000 in
theorem reattach_exact {U : C.MarkBuy} {t : C.MarkTally} {r : ℕ} {n : ℝ}
    (hi : C.DistinctInputs) (hl : C.MarkBound U t r n) (hs : H.support U)
    (hr : ∀ j, Covers (K := K) U (H.remaining j).contact)
    (hp : ∀ j, CoversAt (K := K) U (H.rest.single j)) :
    ∃ (W : C.MarkBuy) (q : C.MarkTally),
      C.MarkBound W q (max r 21) (n + 3 * H.bad.card) ∧
      C.tallyWeight q + 13/4 * H.bad.card + 9/2 * H.coincident.card ≤ C.tallyWeight t +
        14 * H.bases.card + 86 * H.recipients.card +
          (86 + 27/4) * H.senders.card ∧
      (∀ b σ c, U b σ c ⊆ W b σ c) ∧ H.served W ∧
      (∀ j, Covers (K := K) W (H.inbox j).contact) ∧
      ∀ j, CoversAt (K := K) W (E.single j) := by
  obtain ⟨W,q,hb,hw,hU,hc,hq⟩ := H.extend hi hl hs
  refine ⟨W,q,hb,?_,hU,hc,?_,?_⟩
  · linarith only [hw,H.exact_cap]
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


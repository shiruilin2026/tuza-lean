import Tuza.Sub18Coverage

/-! # Retain paid edges and protect every incidence at the exceptional senders -/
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

def longBuy := MarkBuy.pack (fun i : H.bad => E.buyLong i.val)
def longBill : C.MarkTally := fun b σ c => ∑ i : H.bad, E.countLong i.val b σ c

theorem long_local : C.MarkBound H.longBuy H.longBill 21 H.bad.card := by
  have ht := MarkBound.pack (N := fun _ => 1)
    (fun i : H.bad => E.one_long i.val)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at ht
  exact ht

theorem long_cost : C.tallyWeight H.longBill = 58 * H.bad.card := by
  have ht (i : H.bad) : C.tallyWeight (E.countLong i.val) = 58 := by
    have he := h.feasible.occupied_edges
      (IsFeasible.single_sub (E.rule i.val).single (E.rule i.val).long)
    unfold PrimeBatch.countLong
    rw [C.tally_exact]
    unfold PrimeBatch.buyLong
    rw [longCross_bill C he]
    norm_num
  unfold longBill
  rw [C.tally_sum (fun i : H.bad => E.countLong i.val)]
  simp [ht,mul_comm]

theorem all_at_sender {W : C.MarkBuy} (hs : H.served W)
    (hl : ∀ b σ c, H.longBuy b σ c ⊆ W b σ c) (i : H.bad)
    {T : Edges V} {e k : Sym2 V} {σ : C.B → Fin 3}
    (I' : C.Incidence (E.single i.val) T e k) (hn : ¬K.secured b σ c T) :
    ¬Disjoint T (W b σ c) := by
  rcases (E.rule i.val).complete I' with he|he|he
  · subst e
    have hc : Tuza.Requests.crossing (E.long i.val) c := (I'.unpaid hn).1
    refine not_disjoint_iff.mpr ⟨_,I'.demand_mem,hl b σ c ?_⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [PrimeBatch.buyLong,longCross,hc]⟩
  · have ht : (H.receipt i).contact = E.request i.val := E.sent h H.off H.dest H.meet i.val
    rw [he,← ht] at hn ⊢
    exact (hs i K b σ c).2.2.1 hn
  have ht : (H.sender i).contact = E.contact i.val := E.row_contact h i.val
  rw [he,← ht] at hn ⊢
  exact (hs i K b σ c).1 hn

theorem extend {U : C.MarkBuy} {t : C.MarkTally} {r : ℕ} {n : ℝ}
    (hi : C.DistinctInputs) (hl : C.MarkBound U t r n) (hs : H.support U) :
    ∃ (W : C.MarkBuy) (q : C.MarkTally),
      C.MarkBound W q (max r 21) (n + 3 * H.bad.card) ∧
      C.tallyWeight q ≤ C.tallyWeight t + 58 * H.bad.card + H.due ∧
      (∀ b σ c, U b σ c ⊆ W b σ c) ∧ H.served W ∧
      ∀ b σ c (i : H.bad) T e k, C.Incidence (E.single i.val) T e k →
        ¬K.secured b σ c T → ¬Disjoint T (W b σ c) := by
  obtain ⟨V',u,hb,hp,hc⟩ := H.service hi U hs
  let W : C.MarkBuy := fun b σ c => (U b σ c ∪ H.longBuy b σ c) ∪ V' b σ c
  have hg : H.served W := fun i => (hc i).mono
    (fun _ _ _ => union_subset_union subset_union_left (Subset.refl _))
  refine ⟨W,fun b σ c => t b σ c + H.longBill b σ c + u b σ c,?_,?_,
    fun _ _ _ => subset_union_left.trans subset_union_left,hg,?_⟩
  · exact ((hl.union H.long_local).union hb).relax
      (max_le le_rfl ((by decide : 8 ≤ 21).trans (le_max_right _ _))) (by linarith)
  · rw [C.tally_add,C.tally_add,H.long_cost]
    exact add_le_add le_rfl hp
  exact fun _ _ _ i _ _ _ => H.all_at_sender hg
    (fun _ _ _ => subset_union_right.trans subset_union_left) i

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan


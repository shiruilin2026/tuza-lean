import Tuza.LocalJointClaims

/-! # Local marked claims and their joint settlement -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (H : GroupLaw V)





variable {p : ℝ}

def LocalMarkClaim (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy)
    (t : JointDraw V → Draw (ContactIndex V) → C.MarkTally),
    (∀ w s, C.MarkBound (A w s) (t w s) 21 2) ∧
    (𝔼 w, X.claimTallyPrice P Q t w) + R.fee ≤ p ∧
    (∀ w, X.ClaimDraw K D (L w) i R (Q w) (A w)) ∧
    (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem collect_local_claims {q : Fin (singleCount F) → ℝ}
    (B : ∀ i ∈ X.outsiders D, X.LocalMarkClaim P K D L i (q i)) :
    X.LocalJointClaims P K D L (∑ i ∈ X.outsiders D, q i) := by
  let : ∀ i, Nonempty (C.TicketSite (X.entry i)) :=
    fun i => ⟨TicketSite.nil C (X.entry_single i)⟩
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  unfold LocalMarkClaim at B
  choose! R Q A t hl hp ha hf using B
  refine ⟨R,Q,A,t,hf,hl,?_,?_⟩
  · rw [← sum_add_distrib]
    exact sum_le_sum hp
  intro i hi w b σ c s T e k I hd hn hu
  apply ha i hi w b σ c s T e k I hd hn
  exact hu.mono_right (subset_biUnion_of_mem (fun j : X.outsiders D => A j w s b σ c) (mem_univ (⟨i,hi⟩ : X.outsiders D)))

theorem local_claim_page (B : X.LocalPageBill P D L i p 21 2) :
    X.LocalMarkClaim P K D L i p := by
  obtain ⟨q,hq,hb⟩ := B
  unfold LocalOnBill at hb
  choose Q A u hp ha hl using hb
  let t : JointDraw V → Draw (ContactIndex V) → C.MarkTally :=
    fun w s b _ c => if b then u w s c else (A w false s c).card
  refine ⟨TicketSite.nil C (X.entry_single i),Q,fun w s b _ c => A w b s c,t,
    fun w s => MarkBound.of_counts (fun _ => hl w s),?_,?_,?_⟩
  · rw [TicketSite.nil_fee,Rat.cast_zero,add_zero]
    refine le_trans (expect_le_expect ?_) hq
    intro w _
    simp only [claimTallyPrice,t,tallyWeight,↓reduceIte,Bool.false_eq_true,
      Fintype.expect_const,expect_add_distrib] at *
    linarith only [hp w]
  · intro w b σ c s T e k I hd hn hdis
    exact .inr (.inr (ha w K b σ c s T e k I hd hn hdis))
  exact fun j => False.elim (notMem_empty _ j.property)

end
end Tuza.ColorPlan.RegularIndex


import Tuza.Draft22Cover

/-! # §22. One accounting identity for the common cut

Each of the remaining singles has one owner. Each original released base
has one owner, irrespective of the number of uses. Owners may be groups,
as for repeated reds or for a joint purchase with a substitution.
A request has one sender and one recipient. Debits and credits need not be
equal, since the proof sometimes leaves part of the price unused.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)


namespace Draft22
variable {I Ω J : Type*} [Fintype I] [Fintype Ω] [Fintype J]

def subtotal {α : Type*} [Fintype α] (owner : α → I) (cost : α → ℝ) (i : I) : ℝ :=
  ∑ j, if owner j = i then cost j else 0

theorem total {α : Type*} [Fintype α] (owner : α → I) (cost : α → ℝ) :
    ∑ i, subtotal owner cost i = ∑ j, cost j := by
  unfold subtotal
  rw [sum_comm]
  simp

structure Transfers (J I : Type*) where
  sender : J → I
  recipient : J → I
  debit : J → ℝ
  credit : J → ℝ
  nonneg : ∀ j, 0 ≤ credit j
  paid : ∀ j, credit j ≤ debit j

def Transfers.unused (T : Transfers J I) : ℝ :=
  ∑ j, (T.debit j - T.credit j)

omit [Fintype I] in
theorem Transfers.unused_nonneg (T : Transfers J I) : 0 ≤ T.unused :=
  sum_nonneg fun j _ => sub_nonneg.mpr (T.paid j)

def allot (owner : X.further → I) (book : C.release → I) (i : I) : ℝ :=
  subtotal owner (fun s => X.share22 s.val) i + subtotal book (fun _ => 14) i

theorem allot_sum (owner : X.further → I) (book : C.release → I) :
    (∑ i, allot X owner book i) =
      (∑ i ∈ X.further, X.share22 i) + 14 * C.release.card := by
  unfold allot
  rw [sum_add_distrib,total,total,sum_coe_sort X.further X.share22]
  simp [mul_comm]

/-- All charges are for the same auxiliary choices. The distributions of
regular enabling and block matchings are inside the price of each row. -/
def row (q : Ω → I → X.Orders) (amount : Ω → I → C.MarkTally) (i : I) : ℝ :=
  𝔼 ω, (C.tallyWeight (amount ω i) + X.totalOrders P (q ω i))

variable (owner : X.further → I) (book : C.release → I)
    (T : Transfers J I) (q : Ω → I → X.Orders) (amount : Ω → I → C.MarkTally)

def Paid : Prop := ∀ i, row X P q amount i + subtotal T.sender T.debit i ≤
  allot X owner book i + subtotal T.recipient T.credit i

/-- The unused part of a transfer is retained rather than credited again. -/
theorem cancel (hp : Paid X P owner book T q amount) :
    (𝔼 ω, ∑ i, (C.tallyWeight (amount ω i) + X.totalOrders P (q ω i))) + T.unused ≤
      (∑ i ∈ X.further, X.share22 i) + 14 * C.release.card := by
  have ht := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_add_distrib,sum_add_distrib,total,total,allot_sum] at ht
  unfold row at ht
  rw [expect_sum_comm,Transfers.unused,sum_sub_distrib]
  linarith only [ht]

variable [Nonempty Ω]

theorem common_draw (hp : Paid X P owner book T q amount) :
    ∃ ω, C.tallyWeight (fun b σ c => ∑ i, amount ω i b σ c) +
      X.totalOrders P (X.combineOrders (q ω)) + T.unused ≤
      (∑ i ∈ X.further, X.share22 i) + 14 * C.release.card := by
  have hh := le_sub_iff_add_le.mpr (cancel X P owner book T q amount hp)
  obtain ⟨ω,_,hw⟩ := exists_le_of_expect_le univ_nonempty hh
  refine ⟨ω,le_sub_iff_add_le.mp ?_⟩
  rw [sum_add_distrib] at hw
  rw [C.tally_sum (amount ω)]
  exact (add_le_add le_rfl (X.combineOrders_price P (q ω))).trans hw

/-- We can use a final grouped upper count after substitutions. For a
straight union the separate bills give this count by `MarkBound.pack`. -/
def Joint (buy : Ω → C.MarkBuy) (d : ℕ) (L : ℝ) : Prop :=
  ∀ ω, C.MarkBound (buy ω) (fun b σ c => ∑ i, amount ω i b σ c)
    d (L * packingNumber G)

omit [Nonempty Ω] [Fintype Ω] in
theorem union_counts {buy : Ω → I → C.MarkBuy} {d : ℕ} {L : ℝ} {n : Ω → I → ℝ}
    (hh : ∀ ω i, C.MarkBound (buy ω i) (amount ω i) d (n ω i))
    (hn : ∀ ω, ∑ i, n ω i ≤ L * packingNumber G) :
    Joint amount (fun ω => MarkBuy.pack (buy ω)) d L :=
  fun ω => (MarkBound.pack (hh ω)).relax le_rfl (hn ω)

include h hi in
theorem settle {buy : Ω → C.MarkBuy} {d : ℕ} {L : ℝ}
    (hp : Paid X P owner book T q amount)
    (hl : Joint amount buy d L)
    (hc : ∀ ω, ∃ pass, X.Complementary22 K (X.combineOrders (q ω)) (buy ω) pass) :
    ∃ A : X.Balanced K P,
      Cut.IntegerBill (max 17 d) ((5+L) * packingNumber G)
        (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨ω,hw⟩ := common_draw X P owner book T q amount hp
  obtain ⟨pass,hpass⟩ := hc ω
  obtain ⟨Y,u,hu,hR,hm,hloc,hcost⟩ := X.outside22 h hi K P hpass (hl ω)
  have hh : X.totalCharge P u + X.totalOrders P (X.combineOrders (q ω)) ≤ X.allowance := by
    linarith only [X.allocated22 h hi,hcost,hw,T.unused_nonneg]
  obtain ⟨w,π,σ,A,hA⟩ := X.settle_items h hi K P _ hu hR hm hh
  refine ⟨A,?_⟩
  rw [hA]
  have ht := X.itemized_local h hi K _ hu hR hloc w π σ
  rw [← max_assoc,show max 17 7 = 17 by decide,← add_mul,
    show (2:ℝ)+(3+L) = 5+L by ring] at ht
  exact ht

end Draft22

end
end Tuza.ColorPlan.RegularIndex

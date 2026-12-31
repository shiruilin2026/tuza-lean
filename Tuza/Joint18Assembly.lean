import Tuza.Joint18Claim

/-! # Putting all paired requests and all original released bases on the same bill -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
variable {A : C.TicketSheet J} (U : A.Reserve) (h : IsOptimal (triangles G) F)
    {ι : Type*} [Fintype ι] {X : C.MarkBuy} {x : C.MarkTally}
    {d : ℕ} {n : ℝ}

/-- The only global consistency requirement here is the partition of
the paired nominations. Different requests may share released bases. -/
structure Assembly (A : C.TicketSheet J) (ι : Type*) [Fintype ι] where
  claim : ι → A.Claim
  disjoint : Set.PairwiseDisjoint (↑(univ : Finset ι)) (fun i => (claim i).rows)
  full : (univ.biUnion fun i => (claim i).rows) = A.pairedRows

namespace Assembly
variable (S : A.Assembly ι)

def outside : ℕ := ∑ i, (S.claim i).outside
def terms : ℕ := ∑ i, (S.claim i).termCap

theorem accounting :
    A.pairedRows.card + S.outside = 2 * Fintype.card ι ∧ S.terms ≤ 3 * Fintype.card ι := by
  constructor
  · rw [← S.full,card_biUnion S.disjoint,outside,← sum_add_distrib]
    simp only [fun i => (S.claim i).accounting.1,sum_const,card_univ,smul_eq_mul,mul_comm]
  exact (sum_le_sum (s := univ) (fun i _ => (S.claim i).accounting.2)).trans
    (by simp [mul_comm])

structure Paid (S : A.Assembly ι) (hv : IsFeasible (triangles G) F) (U : A.Reserve)
    (Y : C.JointBill) : Prop where
  terms : Y.terms ≤ S.terms
  price : Y.price ≤ (∑ j ∈ A.pairedRows, A.requestRate hv U j) + 29/2 * S.outside
  request : ∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (S.claim i).request →
    ¬Disjoint (S.claim i).request (Y.edges b σ c)
  active : ∀ j ∈ A.primes, ∀ b σ c, A.protectedUse hv U j b c (Y.edges b σ c)

theorem grouped : ∃ Y, S.Paid h.feasible U Y := by
  choose B hB using fun i => (S.claim i).payment U h
  refine ⟨JointBill.pool B,⟨sum_le_sum (fun i _ => (hB i).terms),?_,?_,?_⟩⟩
  · rw [← S.full,sum_biUnion S.disjoint,outside,Nat.cast_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun i _ => (hB i).price)
  · intro K b σ c i hn hd
    exact (hB i).requested b σ c ((S.claim i).triggered h.feasible hn)
      (hd.mono_right (JointBill.includes B i σ))
  intro j hj b σ c
  by_cases hp : (A.row j).paired = true
  · have hx : j ∈ A.pairedRows := mem_filter.mpr ⟨hj,hp⟩
    rw [← S.full] at hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact fun ha hd => (hB i).base j hi b σ c ha (hd.mono_right
      (union_subset_union (Subset.refl _) (JointBill.includes B i σ)))
  exact A.collective_base h.feasible U (mem_filter.mp hj).2
    (fun hh => hp (A.individual j h.feasible U hh)) _

theorem balance {Y : C.JointBill} (hy : S.Paid h.feasible U Y) :
    (A.register h.feasible U).netCost + Y.price + (∑ j ∈ A.unpairedRows, A.unpairedRate j)
      ≤ 14 * C.release.card + ∑ j, (A.row j).role.rate + 29/2 * S.outside := by
  have hb := (A.register h.feasible U).net_budget h
  rw [A.rate_sum h.feasible U] at hb
  linarith only [hb,hy.price,A.row_cap h.feasible U]

/-- The statement retains the unpaired tariffs on the left. The last
term on the right is exactly 14.5 per absent or marked end of a pair.
The upper count, not just its underlying edge union, satisfies the
claimed expectation bound. -/
theorem pay (hd : A.Separate) (hx : A.ready U X) (hl : C.MarkBound X x d n) :
    ∃ (Y : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound Y t (max d 21) (n + C.release.card + S.terms) ∧
      C.tallyWeight t + ((∑ j ∈ A.unpairedRows, A.unpairedRate j : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + ((∑ j, (A.row j).role.rate : ℚ) : ℝ)
          + 29/2 * S.outside ∧
      (∀ b σ c, A.finish h U X b σ c ⊆ Y b σ c) ∧
      (∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (S.claim i).request →
        ¬Disjoint (S.claim i).request (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c, ∀ j ∈ A.primes, ¬K.secured b σ c (A.row j).contact →
        ¬Disjoint (A.row j).contact (Y b σ c) := by
  obtain ⟨B,hB⟩ := S.grouped U h
  obtain ⟨t,ht,ht'⟩ := A.finish_with_bill U h hd hx hl B
  refine ⟨_,t,ht.relax le_rfl (add_le_add le_rfl (Nat.cast_le.mpr hB.terms)),
    ?_,fun _ _ _ => subset_union_left,?_,?_⟩
  · have hb := (Rat.cast_le (K := ℝ)).mpr (S.balance U h hB)
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at hb
    linarith only [hb,ht']
  · intro K b σ c i hn hg
    exact hB.request K b σ c i hn (hg.mono_right subset_union_right)
  intro K b σ c j hj hn hg
  exact hB.active j hj b σ c ((A.row j).activated h.feasible hn)
    (hg.mono_right (union_subset_union (A.keeps h U X b σ c) (Subset.refl _)))

end Assembly
end TicketSheet

end
end Tuza.ColorPlan


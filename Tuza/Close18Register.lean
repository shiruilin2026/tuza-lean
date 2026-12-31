import Tuza.Close18Retain

/-! # Residual service for every unaffected nomination, prime pair and long crossing -/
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

def Rows (A : C.TicketSheet (B.Line J ι)) (U : C.MarkBuy) (R : Finset C.release) :=
  ∀ j, (A.row j).book ∉ R → ∀ b σ c, (A.row j).required b c →
    ¬K.secured b σ c (A.row j).contact → ¬Disjoint (A.row j).contact (U b σ c)

def pairContacts (E : C.PrimeBatch J) (K : C.BlockKit) (U : C.MarkBuy) :=
  ∀ T ∈ E.pairs, Covers (K := K) U T

def transfer : ℝ := ∑ j, H.Y.debit19 H.inbox j
def prior : ℝ := ∑ j : I, H.Y.debit19 H.inbox (.inl j)

theorem excess_cap :
    H.transfer ≤ H.prior + ((∑ j ∈ E.singlesLeft, A.unpairedRate (B.loc ι j) : ℚ) : ℝ) +
        5/4 * H.bad.card := by
  unfold transfer prior
  rw [Fintype.sum_sum_type,← sum_coe_sort E.singlesLeft (fun j => A.unpairedRate (B.loc ι j)),
    Rat.cast_sum,add_assoc]
  apply add_le_add le_rfl
  have hh (i : E.singlesLeft) :
      H.Y.debit19 H.inbox (.inr i) ≤ (A.unpairedRate (B.loc ι i) : ℝ) +
        (if i ∈ H.bad then 5/4 else 0) := by
    split
    · have hu := (H.Y.debit_bounds H.inbox (.inr i)).2
      rcases A.unpaired_bounds (B.loc ι i) with he|he <;> rw [he] <;> norm_num <;> linarith
    rename_i hi
    simpa using H.outside i hi
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm] at ht
  exact ht

def terms (E : C.PrimeBatch J) : ℝ := C.release.card + 3 * E.pairs.card + Fintype.card J

def credit (J : Type*) [Fintype J] : ℝ := 14 * C.release.card + 86 * Fintype.card J +
      (∑ k, ((N k).role.rate : ℝ)) + 27/4 * B.lights.card

set_option maxHeartbeats 500000 in
theorem records :
    ∃ (U : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound U t 21 (terms (C := C) (E := E)) ∧
      C.tallyWeight t + H.transfer + 147/4 * H.switchSet.card ≤
        credit (B := B) (N := N) (J := J) + H.prior ∧
      Rows (A := A) U H.withdrawn ∧ pairContacts E K U ∧
      ∀ b σ c, E.longs b σ c ⊆ U b σ c := by
  obtain ⟨P,hp⟩ := S.matching
  obtain ⟨Z,hZ⟩ := P.grouped A.plain h
  let U : C.MarkBuy := fun b σ c => H.retained b σ c ∪ Z.edges b σ c ∪ E.longs b σ c
  refine ⟨U,_,((H.retained_bound.union Z.bound).union E.long_bound).relax
    (by decide) (add_le_add (add_le_add le_rfl ?_) le_rfl),?_,?_,?_,fun _ _ _ => subset_union_right⟩
  · simpa only [Fintype.card_coe] using (show (Z.terms : ℝ) ≤ 3 * Fintype.card E.pairs from
      by exact_mod_cast hZ.terms)
  · rw [C.tally_add,C.tally_add,H.retained_weight,E.long_cost h]
    have hh := (Rat.cast_le (K := ℝ)).mpr H.register_cap
    have ht := (Rat.cast_le (K := ℝ)).mpr hZ.price
    unfold credit
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,
      Rat.cast_sum] at hh ht ⊢
    have he := H.excess_cap
    rw [Rat.cast_sum] at he
    linarith only [he,hh,ht,Z.paid]
  · intro j hw b σ c hr _ hd
    have have_hit : ¬Disjoint (A.row j).contact
        ((A.register h.feasible A.plain).edges b c ∪ Z.edges b σ c) := by
      by_cases ha : A.alone h.feasible A.plain j
      · exact hZ.active j (mem_filter.mpr ⟨mem_univ _,ha.1⟩) b σ c hr.1
      exact fun hg => A.hits j h.feasible A.plain hr ha (hg.mono_right subset_union_left)
    obtain ⟨e,he,hg⟩ := not_disjoint_iff.mp have_hit
    apply disjoint_left.mp hd he
    apply mem_union_left
    exact (mem_union.mp hg).elim (fun hu => mem_union_left _ (H.keep_edge j hw he hu))
      (fun hu => mem_union_right _ hu)
  intro T ht b σ c hn hd
  have hx : P.request ⟨T,ht⟩ = T := by rw [hp]
  rw [← hx] at hn hd
  exact hZ.request _ b σ c (P.joint_of_missed h.feasible _ hn)
    (hd.mono_right (subset_union_right.trans subset_union_left))

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan


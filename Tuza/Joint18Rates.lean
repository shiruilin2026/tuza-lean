import Tuza.SharedTicketsAccount

/-! # Dividing the D′ request allowance among the actual rows (§18) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketPortfolio
variable (P : C.TicketPortfolio D)

/-- Paired collective users receive 14.5. Unpaired users receive up to
12, reduced to 10.75 in the special one-user case. The individual
allowance includes precisely its own expected cancellation. -/
def requestRate (a : V) : ℚ :=
  if P.pairedMode then 261/8 - D.saved P.L P.M P.B a (P.Y a) (P.T a)
  else if a ∈ P.paired then 29/2
  else if P.I.card = 1 then Credits.singleAllowance P.L.card P.M.card P.B.card
  else 12

theorem request_cap (hn : ¬P.pairedMode) (a : V) : P.requestRate a ≤ 29/2 := by
  rw [requestRate,ite_eq_right hn]
  unfold Credits.singleAllowance
  split_ifs <;> norm_num

theorem request_sum : (∑ a ∈ P.I, P.requestRate a) ≤ P.individualDebit + P.allowance := by
  by_cases hp : P.pairedMode
  · simp only [requestRate,hp,↓reduceIte,individualDebit]
    exact le_add_of_nonneg_right P.allowance_nonneg
  rw [individualDebit,ite_eq_right hp,zero_add]
  have cap : (∑ a ∈ P.I, P.requestRate a) ≤ 29/2 * P.I.card :=
    (sum_le_sum (s := P.I) (fun a _ => P.request_cap hp a)).trans
      (by simp [mul_comm])
  unfold allowance
  split
  · exact cap
  rename_i hn
  obtain ⟨hc,hz⟩ := not_or.mp hn
  by_cases hi : P.I = ∅
  · simp [hi]
  rw [ite_eq_right (not_or.mpr ⟨hi,hp⟩)]
  have miss (h : P.I.card ≤ 2) : ∃ a ∈ P.I, a ∉ P.paired := by
    exact not_subset.mp (fun hs => hp ⟨hc,hz,hi,h,hs⟩)
  split
  · rename_i hk
    obtain ⟨a,ha,hm⟩ := miss (by omega)
    have he : P.I = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
      (by simp [hk])).symm
    have hr : P.requestRate a = Credits.singleAllowance P.L.card P.M.card P.B.card := by
      simp [requestRate,hp,hm,hk]
    rw [he,sum_singleton,hr]
  split
  · rename_i hk
    obtain ⟨a,ha,hm⟩ := miss hk.le
    have h₁ : (P.I.erase a).card = 1 := by rw [card_erase_of_mem ha,hk]
    have hs := sum_le_sum (s := P.I.erase a) (fun y _ => P.request_cap hp y)
    rw [sum_const,h₁,one_smul] at hs
    rw [← add_sum_erase _ _ ha]
    have hr : P.requestRate a = 12 := by simp [requestRate,hp,hm,hk]
    linarith only [hr,hs]
  exact cap

end TicketPortfolio

namespace TicketSheet
variable (A : C.TicketSheet J) (hv : IsFeasible (triangles G) F) (U : A.Reserve)

def requestRate (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J) : ℚ :=
  (A.portfolio hv U (A.row j).book).requestRate (A.row j).a

def primes := univ.filter (fun j => (A.row j).role = .prime)

include hv

theorem request_sum :
    (∑ j ∈ A.primes, A.requestRate hv U j) ≤
      (A.register hv U).individuals + (A.register hv U).allowance := by
  let q := A.requestRate hv U
  have hp (i : C.release) :
      (∑ a ∈ (A.portfolio hv U i).I, (A.portfolio hv U i).requestRate a) =
        ∑ j ∈ A.primes, if (A.row j).book = i then q j else 0 := by
    rw [← sum_filter]
    have hh : (A.portfolio hv U i).I =
        (A.primes.filter (fun j => (A.row j).book = i)).image (fun j => (A.row j).a) := by
      change A.rangeAt i .prime = _
      simp only [rangeAt,primes,filter_filter,and_comm]
    rw [hh,sum_image]
    · refine sum_congr rfl fun j hj => ?_
      have he := (mem_filter.mp hj).2
      unfold q requestRate
      rw [he]
    intro k hk l hl he
    exact A.at_pair k hv ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) he
  have ht := sum_le_sum (s := univ) fun i _ => (A.portfolio hv U i).request_sum
  simp_rw [hp] at ht
  rw [sum_comm,sum_add_distrib] at ht
  simp only [sum_ite_eq,mem_univ,↓reduceIte] at ht
  exact ht

end TicketSheet

end
end Tuza.ColorPlan


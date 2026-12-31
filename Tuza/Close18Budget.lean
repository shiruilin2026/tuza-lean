import Tuza.Close18Late

/-! # Subtracting only the canceled release tickets from the paired sheet -/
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

def retainedPrice (t : C.release) : ℚ :=
  if t ∈ H.withdrawn then 0 else (A.portfolio h.feasible A.plain t).outlay

theorem local_cap (t : C.release) :
    H.retainedPrice t + A.reserveRate h.feasible t +
      (if t ∈ H.bases then 5/4 else 0) + (if t ∈ H.withdrawn then 147/4 else 0) ≤
        14 + (A.portfolio h.feasible A.plain t).gross := by
  unfold retainedPrice
  by_cases hw : t ∈ H.withdrawn
  · have hb : t ∈ H.bases := image_mono (fun i : H.bad => (H.sender i).book) (subset_univ _) hw
    rw [ite_eq_left hw,ite_eq_left hw,ite_eq_left hb]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [H.reserve_bad,H.gross_bad,(mem_filter.mp hi).2,card_empty,Nat.cast_zero]
    norm_num
  rw [ite_eq_right hw,ite_eq_right hw,add_zero]
  split
  · rename_i hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact H.late_price i (fun hi => hw (mem_image_of_mem _ hi))
  rw [add_zero]
  exact A.per_book h S.fixed _

theorem register_cap :
    (∑ i, H.retainedPrice i) + (∑ j ∈ A.pairedRows, A.requestRate h.feasible A.plain j) +
      (∑ j ∈ E.singlesLeft, A.unpairedRate (B.loc ι j)) +
        5/4 * H.bad.card + 147/4 * H.switchSet.card ≤
    14 * C.release.card + 28 * Fintype.card J +
        (∑ k, (N k).role.rate) + 27/4 * B.lights.card := by
  have hh := sum_le_sum (s := univ) (fun i _ => H.local_cap i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,A.reserve_sum,S.remainder,
    sum_image B.loc_inj.injOn,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter] at hh
  have he : (∑ i, (A.portfolio h.feasible A.plain i).gross) =
      (∑ j, (A.row j).role.rate) := A.rate_sum h.feasible _
  have hl : (∑ i, (A.row (.inr i)).role.rate) = 27/4 * B.lights.card := by
    simp only [fun i => (S.light i).2,TicketRole.rate,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  rw [sum_add_distrib,he,Fintype.sum_sum_type,S.charges,hl] at hh
  have hw : H.withdrawn.card = H.switchSet.card := card_image_of_injective _ H.books
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,hw,H.counts.2.2] at hh
  linarith only [hh]

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan


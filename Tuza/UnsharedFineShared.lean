import Tuza.UnsharedFineRegister
import Tuza.DuoGiverTotal

/-! # Billing both types of one-sided tickets at their reduced prices -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace TicketSite
variable (R : C.TicketSite S)

def headCount : ℚ := ∑ j, if (R.request j).role = .heads then 1 else 0

def fineFee : ℚ := R.netFee - 29/32 * R.headCount

theorem fine_le : R.fineFee ≤ R.netFee := by
  unfold fineFee headCount
  exact sub_le_self _ (by positivity)

theorem fine_heads (hr : R.DuoRoles) (hf : R.fee = 5) : R.fineFee ≤ R.fee - 29/32 := by
  have hh : ∃ j, (R.request j).role = .heads := by
    by_contra! hn
    have h' (j) : (R.request j).role = .light := (hr j).1.resolve_right (hn j)
    have hx : (R.contacts.card : ℚ) * (27/4) = 5 := by simpa [fee,h',TicketRole.rate] using hf
    by_cases h : R.contacts.card = 0
    · norm_num [h] at hx
    have hc : (1:ℚ) ≤ R.contacts.card := by exact_mod_cast (show 1 ≤ R.contacts.card by omega)
    linarith
  obtain ⟨j,hj⟩ := hh
  have hc : 1 ≤ R.headCount := by
    rw [headCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hp : 1 ≤ (univ.filter (fun j => (R.request j).role = .heads)).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact_mod_cast hp
  unfold fineFee
  linarith only [hc,R.net_le]

end TicketSite

namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K)
    (A : C.TicketSheet (J ⊕ B.lights))
    (hl : ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hr : A.Unpaired)

def fineShared (π : Order V) : C.MarkBuy :=
  fun b σ c => (A.register h.feasible A.plain).fine b σ c ∪ B.own π b σ c

include h hl hr in
theorem fine_shared :
    (𝔼 π, markBill (C := C) (B.fineShared h A π)) +
      1/4 * (∑ j, if (A.row (.inl j)).role = .light then (1:ℚ) else 0) +
      29/32 * (∑ j, if (A.row (.inl j)).role = .heads then (1:ℚ) else 0) ≤
      (∑ i, B.price i) + 14 * C.release.card + ∑ j, (A.row (.inl j)).role.rate := by
  have hm := expect_le_expect (s := univ) fun π _ =>
    MarkBuy.union_bound (C := C) (A.register h.feasible A.plain).fine (B.own π)
  rw [expect_add_distrib,Fintype.expect_const,B.own_mean] at hm
  change (𝔼 π, markBill (C := C) (B.fineShared h A π)) ≤ _ at hm
  have hh := A.fine_budget h A.plain hr
  simp only [Fintype.sum_sum_type] at hh
  have hL : (∑ i, (A.row (.inr i)).role.rate) = 27/4 * B.lights.card := by
    simp only [fun i => (hl i).2,TicketRole.rate,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  have hu : 0 ≤ ∑ i, if (A.row (.inr i)).role = .light then (1:ℚ) else 0 :=
    sum_nonneg fun i _ => by split <;> norm_num
  have hv : 0 ≤ ∑ i, if (A.row (.inr i)).role = .heads then (1:ℚ) else 0 :=
    sum_nonneg fun i _ => by split <;> norm_num
  linarith only [hh,hm,hL,B.budget,hu,hv]

include h hl in
theorem fine_head (π : Order V) (σ : C.B → Fin 3) (c : V → Bool) (i : B.sites)
    {e k : Sym2 V} (I : C.Incidence i.val T e k)
    (hn : e = B.edge i → C.BasicKey e k → B.duty i π T k) (hu : ¬K.secured true σ c T) :
    ¬ Disjoint T (B.fineShared h A π true σ c) := by
  have hL : ∀ W ∈ B.lights, (A.register h.feasible A.plain).HasLight W := by
    intro W hW
    let j : B.lights := ⟨W,hW⟩
    change (A.register h.feasible A.plain).HasLight j.val
    rw [← (hl j).1]
    exact A.light (.inr j) h.feasible A.plain (hl j).2
  rw [fineShared,Register.fine_head,union_comm]
  exact B.head_hit π c σ _ hL h.feasible i I hn hu

end WeakBatch

namespace ScarceTable
variable (Y : C.ScarceTable) {D E : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)

namespace Shared
variable {h Y L M pre I P Q K} (B : Y.Shared h L M pre I P Q K)


variable (A : C.TicketSheet (J ⊕ B.batch.lights))
    (hl : ∀ i : B.batch.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hr : A.Unpaired)

include hl hr in
theorem fine_billed :
    (((𝔼 π, markBill (C := C) (B.batch.fineShared h A π)) +
      1/4 * (∑ j, if (A.row (.inl j)).role = .light then (1:ℚ) else 0) +
      29/32 * (∑ j, if (A.row (.inl j)).role = .heads then (1:ℚ) else 0) : ℚ) : ℝ) +
      I.totalOrders P (Y.orders I Q h.feasible) +
      (∑ T ∈ D, L.budget (Y.enlarged L M pre Q) T) ≤
    86 * C.scarceSites.card + 14 * C.release.card + (∑ T ∈ D, L.budget pre T) +
      Y.revenue Q +
        ((∑ j, (A.row (.inl j)).role.rate : ℚ) : ℝ) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (B.batch.fine_shared h A hl hr)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sum] at hh ⊢
  change _ ≤ ((∑ i, (B.price i : ℝ)) + _ + _) at hh
  linarith only [hh,B.paid]


end Shared
end ScarceTable
end
end Tuza.ColorPlan

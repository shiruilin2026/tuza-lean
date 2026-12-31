import Tuza.LightRebate

/-! # Simultaneous light refunds for the outside sites in an unpaired sheet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K)
    (A : C.TicketSheet (J ⊕ B.lights)) (X : Order V → C.MarkBuy)
    (hl : ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hr : A.Unpaired)
include h hl hr

theorem light_receipt :
    B.outlay + (A.register h.feasible A.plain).netCost +
      1/4 * (∑ j, if (A.row (.inl j)).role = .light then (1:ℚ) else 0) ≤
        (∑ i, B.price i) + 14 * C.release.card + ∑ j, (A.row (.inl j)).role.rate := by
  have hh := A.light_budget h A.plain hr
  simp only [Fintype.sum_sum_type] at hh
  have hL : (∑ i, (A.row (.inr i)).role.rate) = 27/4 * B.lights.card := by
    simp only [fun i => (hl i).2,TicketRole.rate,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  have hu : 0 ≤ ∑ i, if (A.row (.inr i)).role = .light then (1:ℚ) else 0 :=
    sum_nonneg fun i _ => by split <;> norm_num
  linarith only [hh,hL,B.budget,hu]

theorem light_shared :
    (𝔼 π, markBill (C := C) (B.shared h A A.plain X π)) +
      1/4 * (∑ j, if (A.row (.inl j)).role = .light then (1:ℚ) else 0) ≤
      (𝔼 π, markBill (C := C) (X π)) + (∑ i, B.price i) +
        14 * C.release.card + ∑ j, (A.row (.inl j)).role.rate := by
  have hh (π : Order V) : markBill (C := C) (B.shared h A A.plain X π) ≤
      markBill (C := C) (X π) + (A.register h.feasible A.plain).netCost +
        markBill (C := C) (B.own π) :=
    (MarkBuy.union_bound (A.finish h A.plain (X π)) (B.own π)).trans
      (add_le_add (A.net_bound h A.plain (X π) hr.separate (hr.ready (X π))) le_rfl)
  have hm := expect_le_expect (s := univ) fun π _ => hh π
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,B.own_mean] at hm
  linarith only [hm,B.light_receipt h A hl hr]

end WeakBatch

namespace ScarceTable
variable (Y : C.ScarceTable) {D E : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)

namespace Shared
variable {h Y L M pre I P Q K} (B : Y.Shared h L M pre I P Q K)


variable (A : C.TicketSheet (J ⊕ B.batch.lights))
    (X : Order V → C.MarkBuy)
    (hl : ∀ i : B.batch.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hr : A.Unpaired)

include hl hr in
theorem light_billed :
    (((𝔼 π, markBill (C := C) (B.batch.shared h A A.plain X π)) +
      1/4 * (∑ j, if (A.row (.inl j)).role = .light then (1:ℚ) else 0) : ℚ) : ℝ) +
      I.totalOrders P (Y.orders I Q h.feasible) +
      (∑ T ∈ D, L.budget (Y.enlarged L M pre Q) T) ≤
    86 * C.scarceSites.card + 14 * C.release.card + (∑ T ∈ D, L.budget pre T) +
      Y.revenue Q + ((𝔼 π, markBill (C := C) (X π)) : ℚ) +
        ((∑ j, (A.row (.inl j)).role.rate : ℚ) : ℝ) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (B.batch.light_shared h A X hl hr)
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sum] at hh ⊢
  change _ ≤ ((_ : ℝ) + (∑ i, (B.price i : ℝ)) + _ + _) at hh
  linarith only [hh,B.paid]


end Shared
end ScarceTable
end
end Tuza.ColorPlan

import Tuza.Unified18Stubs
import Tuza.LocalReceipts

/-! # Charge the §20 priority account with arbitrary §19 receipts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut WeakBatch
namespace RegularIndex
variable (X : C.RegularIndex) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (K : C.BlockKit) {O : Finset (Edges V)} (L : C.KLabels O)
    (M : ShortGrouping O L.red L.spoke) (Y : C.ScarceTable)
    (U : Finset (Fin (singleCount F))) (R : ∀ i, C.TicketSite (X.entry i))
    {ι : Type*} [Fintype ι] (Z : ι → C.Short19Request) (E : C.PrimeBatch J)

variable (B : Y.Shared h L M ∅ X P (Y.inbox19 Z) K)
    {A : C.TicketSheet (B.batch.Line J (X.Stubs U R))}
    (S : B.batch.Schema h E (X.stub U R) A)

include S
set_option maxHeartbeats 470000 in
theorem unified_price :
    (((𝔼 π, markBill (C := C) (B.batch.shared h A A.plain (blank C) π)) +
      (A.register h.feasible A.plain).individuals +
      (A.register h.feasible A.plain).allowance : ℚ) : ℝ) +
      X.totalOrders P (Y.orders X (Y.inbox19 Z) h.feasible) +
      (∑ T ∈ O, L.budget (Y.enlarged L M ∅ (Y.inbox19 Z)) T) ≤
      86 * C.scarceSites.card + 14 * C.release.card + 86 * O.card + (∑ j, Y.debit19 Z j) +
        (∑ i ∈ U, ((R i).fee : ℝ)) + 28 * Fintype.card J := by
  have hb := B.budget A A.plain (blank C) S.light S.fixed.separate
    (fun π => S.fixed.ready (blank C π))
  have hz : (𝔼 π, markBill (C := C) (blank C π)) = 0 := by simp [blank,markBill]
  have he : (∑ T ∈ O, L.budget ∅ T) = 86 * O.card := by simp [KLabels.budget,mul_comm]
  rw [hz,he,S.charges,X.stub_fee] at hb
  simp only [Rat.cast_zero,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_sum] at hb ⊢
  linarith only [hb,Y.revenue19 Z]

end RegularIndex

end
end Tuza.ColorPlan


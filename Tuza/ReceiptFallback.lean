import Tuza.ReceiptLong
import Tuza.ReceiptMixedBills
import Tuza.UnsharedUniform

/-! # Quantized residual prices for the joint local account -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


theorem LocalMarkClaim.mono {X : C.RegularIndex} {P : X.Plans} {K : C.BlockKit}
    {D : Finset (Edges V)} {L : JointDraw V → GroupLaw V} {p q : ℝ}
    (H : X.LocalMarkClaim P K D L i p) (hp : p ≤ q) :
    X.LocalMarkClaim P K D L i q := by
  obtain ⟨R,Q,A,u,hl,hq,ha,hf⟩ := H
  exact ⟨R,Q,A,u,hl,hq.trans hp,ha,hf⟩

def ShortPaymentPair (i : Fin (singleCount F)) : Prop :=
  ∃ T U e r, e ∈ G.edgeSet ∧ C.PayTogether T U r ∧
    ∀ ⦃W g k⦄, C.Incidence (X.entry i) W g k → g = e ∨ W = T ∨ W = U

theorem fallback_open (ho : i ∈ X.openPairs) : X.ShortPaymentPair i := by
  obtain ⟨_,T,U,A,_,_⟩ := mem_filter.mp ho
  obtain ⟨e,r,he,H,hH⟩ := A.rules
  exact ⟨T,U,e,r,he,H,hH⟩

def smallFee (i : Fin (singleCount F)) : ℕ :=
  if i ∉ X.retainedSites then 26 else
  if X.GiantResidual i then 46 else
  if X.manyBases i then 55 else if i ∈ X.baseUsers then 53 else 26

def fallbackUnits (i : Fin (singleCount F)) : ℕ :=
  if (contactVertices G (X.entry i)).card ≤ 21 ∧ i ∉ X.openPairs then X.smallFee i
  else if X.ShortPaymentPair i then 62 else 120

theorem fee_le (i) : X.smallFee i ≤ 55 := by unfold smallFee; split_ifs <;> decide

theorem fallback_cap (i) : X.fallbackUnits i ≤ 120 := by
  unfold fallbackUnits
  split
  · exact (X.fee_le i).trans (by decide)
  split <;> decide

theorem fallback_small (hs : (contactVertices G (X.entry i)).card ≤ 21) :
    X.fallbackUnits i ≤ 62 := by
  unfold fallbackUnits
  by_cases ho : i ∈ X.openPairs
  · simp [ho,X.fallback_open ho]
  rw [ite_eq_left ⟨hs,ho⟩]
  exact (X.fee_le i).trans (by decide)

variable [Nonempty V]
include h hi

theorem local_reprice (Z : C.KLabels X.shortMembers) (hu : i ∈ X.outstanding)
    (hs : (contactVertices G (X.entry i)).card ≤ 21) (ho : i ∉ X.openPairs) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (86 + (X.smallFee i : ℝ)/4) := by
  have hc := (X.local_claim_cases h (X.outstanding_local hu)).resolve_right (not_lt_of_ge hs)
  refine X.localize_claim h P K _ _ ?_ hs
  unfold smallFee
  split
  · rename_i hn
    exact X.duo_claim_mono K P _ _ (X.reserve_price h hi K P _ _ hc hn) (by norm_num)
  split
  · rename_i hg
    exact X.duo_claim_mono K P _ _ (X.giant_uniform h hi K P _ _ hg) (by norm_num)
  apply X.duo_claim_mono K P _ _ (X.user_direct h hi K P Z (mem_sdiff.mpr ⟨hc,ho⟩))
  unfold ordinaryDebit
  split_ifs <;> norm_num

theorem local_fallback (Z : C.KLabels X.shortMembers) (hu : i ∈ X.outstanding) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i
      (86 + (X.fallbackUnits i : ℝ)/4) := by
  unfold fallbackUnits
  split
  · rename_i H
    exact X.local_reprice h hi K P Z hu H.1 H.2
  split
  · rename_i hf
    obtain ⟨T,U,e,r,he,A,hr⟩ := hf
    exact (X.pair_mark_local K P _ _ he A hr).mono (by norm_num)
  have ha := X.page_pending_sub (X.local_claim_pending_sub (X.outstanding_local hu))
  refine (X.joint_prices h hi P K Z (X.pending_smaller ha)).mono ?_
  unfold jointPrice
  have ht := X.local_claim_price_le i
  have hb := X.page_price_le i
  split <;> push_cast <;> linarith only [ht,hb,X.pending_upper i]

end
end Tuza.ColorPlan.RegularIndex


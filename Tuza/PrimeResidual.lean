import Tuza.PrimeClaim
import Tuza.ClaimPrice

/-! # Constraints on any outstanding short single paired with an exterior addition -/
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


def PrimeResidual (i : Fin (singleCount F)) : Prop :=
  ∃ T W e f r, C.PrimeRule (X.entry i) T W e f r ∧
    3 ≤ (C.fullTriangles e).card ∧ ¬ X.ToRegular i T ∧
    (6 ≤ (C.fullTriangles e).card ∨ X.Near X.paidSitesAll i T ∨ X.FacingDisp i T) ∧
    (∃ L : C.KLabels X.shortMembers,
      ¬ X.Cleared ∅ i T ∨
        86 < 116 * rate (C.fullTriangles e).card + 93/4 +
          X.headRate X.paidSitesAll (X.selectedRule L) i T)

include h hi

theorem prime_heads (A : C.PrimeRule (X.entry i) T W e f r)
    (hc : X.Cleared ∅ i T)
    (hp : 116 * rate (C.fullTriangles e).card + 93/4 + X.headRate D L i T ≤ 86) :
    X.MarkClaim K P D L i 86 :=
  X.claim_mark K P D L (X.finish_duo K P D L (A.light_plan h K hp)
    (X.head_estimate h hi K P D L A.primary A.short A.partner hc le_rfl))

theorem prime_pending (hu : i ∈ X.claimPending) (A : C.PrimeRule (X.entry i) T W e f r)
    (hr : X.ScarceOpposite i) : X.PrimeResidual i := by
  have hn := (mem_filter.mp hu).2
  have hm : ¬ ((C.fullTriangles e).card ≤ 2 ∨ X.ToRegular i T ∨
      (C.fullTriangles e).card ≤ 5 ∧ ¬X.Near X.paidSitesAll i T ∧ ¬X.FacingDisp i T) := by
    intro H
    apply hn
    intro K P L
    apply X.prime_claim h hi K P _ _ A hr
    apply prime_rate
    rcases H with he|ht|⟨he,hn,hf⟩
    · exact .inl he
    · exact .inr (.inl (by simp [outerType,ht]))
    by_cases ht : X.ToRegular i T
    · exact .inr (.inl (by simp [outerType,ht]))
    exact .inr (.inr (.inr ⟨he,by simp [outerType,ht,hn,hf]⟩))
  rw [not_or,not_or] at hm
  refine ⟨_,_,_,_,_,A,by omega,hm.2.1,?_,?_⟩
  · by_cases he : 6 ≤ (C.fullTriangles e).card
    · exact .inl he
    exact .inr (by_contra fun hc => hm.2.2 ⟨by omega,not_or.mp hc⟩)
  by_contra hz
  apply hn
  intro K P L
  exact X.prime_heads h hi K P _ _ A (by_contra fun hv => hz ⟨L,.inl hv⟩)
    (le_of_not_gt fun hv => hz ⟨L,.inr hv⟩)

end
end Tuza.ColorPlan.RegularIndex


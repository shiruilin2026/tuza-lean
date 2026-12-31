import Tuza.BaseTotal
import Tuza.MultipleReserve

/-! # Separate rates for multiple additions and the other short lists -/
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




def manyBases (i : Fin (singleCount F)) : Prop :=
  ∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅

def ordinaryDebit (i : Fin (singleCount F)) : ℝ := if X.manyBases i then 55/4 else if i ∈ X.baseUsers then 53/4 else 13/2

def prepaidDebit (i : Fin (singleCount F)) : ℝ :=
  if X.manyBases i then -8 else if i ∈ X.baseUsers then 1 else 13/2

include h hi

theorem user_direct (Z : C.KLabels X.shortMembers) (hu : i ∈ X.claimPending \ X.openPairs) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + X.ordinaryDebit i) := by
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
  rw [ordinaryDebit]
  split
  · exact X.duo_claim_mono K P _ _ (X.other_price h hi K P Z hu ho) (by norm_num)
  rename_i hn
  by_cases hb : i ∈ X.baseUsers
  case neg =>
    rw [ite_eq_right hb]
    exact X.duo_claim_mono K P _ _ (X.other_outside h hi K P _ _ hu ho hb) (by norm_num)
  rw [ite_eq_left hb]
  rcases X.outer_pending h hi (X.claim_pending_sub hu) with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ht,_⟩|H|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · rcases A with H|⟨_,H,_⟩|⟨_,_,_,_,_,_,H,_⟩
    · exact False.elim (ho (mem_filter.mpr ⟨hu,H⟩))
    · exact X.no_consent K P _ _ (H.pay (fun _ => noneAllowed _) (u := -11/2)
        (by rw [units_none]; norm_num)) (by norm_num)
    exact X.duo_claim_mono K P _ _ (X.direct_M h K P _ _ H) (by norm_num)
  · exact X.duo_claim_mono K P _ _ (X.fifth_light h hi K P _ _ A J hb) (by norm_num)
  · exact X.duo_claim_mono K P _ _ (X.duo_best h hi K P Z A
      (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))).2.2.1) (by norm_num)
  · exact X.duo_claim_mono K P _ _ (X.growing_light h hi K P _ _ hu A J ht) (by norm_num)
  · exact False.elim (hn H)
  exact X.duo_claim_mono K P _ _ (X.narrow_light h hi K P _ _ hu A hg hb B hp) (by norm_num)

theorem user_released (hu : i ∈ X.claimPending \ X.openPairs) :
    X.SharedClaim K P D L (releasedEdges C) i (86 + X.prepaidDebit i) := by
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
  rw [prepaidDebit]
  split
  · rename_i hp
    obtain ⟨u,v,x,he,A,hg⟩ := hp
    exact X.shared_partial K P _ _ (X.multiple_bases h K P D L he A hg) (by norm_num)
  split
  · rename_i hp
    rw [show (86:ℝ) + 1 = 87 by norm_num]
    exact X.base_paid h K P D L hp
  rename_i hn
  exact X.shared_mark K P D L (X.other_outside h hi K P D L hu ho hn) (by norm_num)

end
end Tuza.ColorPlan.RegularIndex

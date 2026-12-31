import Tuza.BaseJoint
import Tuza.DuoReleased
import Tuza.MultipleShared

/-! # Repricing the remaining short lists when all released bases are covered -/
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


def coveredCases (i : Fin (singleCount F)) : Prop :=
  (∃ e f g r, C.ThirdGrowth (X.entry i) e f g r) ∨
  (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
  (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅)

def baseUsers : SiteSet F := X.residualSites.filter X.coveredCases

theorem user_sub : X.baseUsers ⊆ X.residualSites := filter_subset _ _

include h

theorem third_bases (A : C.ThirdGrowth (X.entry i) e f g r) :
    X.PartialBill K P D L i (fun _ T => ¬∃ a ∈ releasedEdges C, a ∈ T) 87 := by
  obtain ⟨p,B⟩ := A.basic.primary
  let Y : SplitPurchase V := Tuza.Requests.buy (fun _ _ => act f p) f
  let Z := Tuza.Requests.long (ContactIndex V) e
  have hq : Tuza.Requests.bill Y = 29 := by
    rw [show Tuza.Requests.bill Y = 116 * mass (act f p) from
      (bill_buy _ _).trans (charge_always (act f p)),Tuza.Requests.activation B.triangle]
    norm_num
  have hz : Tuza.Requests.bill Z = 58 :=
    long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
  refine ⟨X.noRequests,fun _ b s c => Z b s c ∪ Y b s c,?_,?_⟩
  · have hh := (Rat.cast_le (K := ℝ)).mpr ((bill_union Z Y).trans (add_le_add hz.le hq.le))
    rw [X.no_orders,Fintype.expect_const]
    push_cast at hh ⊢
    linarith only [hh]
  intro w b σ c s T a k I hd hu hh hn
  exfalso
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exact disjoint_left.mp hh I.demand_mem (mem_union_left _ (mem_buy (I.unpaid hu).1))
  · by_cases ht : T ∈ C.basicTriangles a
    · obtain rfl := A.short_basic B ht
      have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.second) B.trial.blue
      exact disjoint_left.mp hh (by simp : a ∈ _) (mem_union_right _ (mem_buy ha))
    obtain ⟨_,_,_,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact hn (released_hit J.member)
  obtain ⟨_,_,_,J,_,rfl⟩ := A.from_third h I.full
  exact hn (released_hit J.member)

theorem base_paid (hu : i ∈ X.baseUsers) :
    X.SharedClaim K P D L (releasedEdges C) i 87 := by
  have hh := X.retained_sub (mem_sdiff.mp (X.user_sub hu)).1
  rcases (mem_filter.mp hu).2 with ⟨e,f,g,r,A⟩|⟨e,f,g,r,t,A⟩|⟨u,v,x,he,A,hg⟩
  · exact X.shared_partial K P _ _ (X.third_bases h K P D L A) le_rfl
  · have hn := (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hh))).2.2.1
    exact X.shared_partial K P _ _ (X.duo_released h K P D L A hn) (by norm_num)
  exact X.shared_partial K P _ _ (X.multiple_bases h K P D L he A hg) (by norm_num)

include hi

theorem other_outside (hu : i ∈ X.claimPending) (ho : i ∉ X.openPairs) (hn : i ∉ X.baseUsers) :
    X.MarkClaim K P D L i (185/2) := by
  by_cases hr : i ∈ X.retainedSites
  case neg => exact X.reserve_price h hi K P D L hu hr
  have hh : ¬X.coveredCases i := fun H => hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hr,ho⟩,H⟩)
  rcases X.outer_pending h hi (X.claim_pending_sub hu) with A|⟨e,f,g,r,t,A,J,hb⟩|H|
      ⟨e,f,g,r,q,d,t,A,_⟩|H|⟨e,f,g,r,p,A,_⟩
  · rcases A with H|⟨_,H,_⟩|⟨_,_,_,_,_,_,H,_⟩
    · exact False.elim (ho (mem_filter.mpr ⟨hu,H⟩))
    · exact X.no_consent K P D L (H.pay (fun _ => noneAllowed _) (u := -11/2)
        (by rw [units_none]; norm_num)) (by norm_num)
    exact X.direct_M h K P D L H
  · exact X.duo_claim_mono K P D L (X.fifth_light h hi K P D L A J hb) (by norm_num)
  · exact False.elim (hh (.inr (.inl H)))
  · exact False.elim (hh (.inl ⟨_,_,_,_,A⟩))
  · exact False.elim (hh (.inr (.inr H)))
  exact False.elim (hh (.inl ⟨_,_,_,_,A⟩))

end
end Tuza.ColorPlan.RegularIndex

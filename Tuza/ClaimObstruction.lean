import Tuza.PrimeResidual
import Tuza.ScarceReductionOuter
import Tuza.UnsharedClaim
import Tuza.DuoResidual
import Tuza.MultipleClaim
import Tuza.TripleClaim

/-! # Exhaustion of the possible unpaid single sites -/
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


def OppositeResidual (i : Fin (singleCount F)) : Prop :=
  ∃ T e k j, C.Incidence (X.entry i) T e k ∧ ¬C.Dispensable (X.entry i) T ∧
    X.BasicOpposite i T j ∧ X.entry j ∉ C.scarceSites

def ClaimObstruction (i : Fin (singleCount F)) : Prop :=
  X.OppositeResidual i ∨ X.PrimeResidual i ∨ X.GiantResidual i ∨
    ((∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∧ X.DuoResidual i) ∨ X.MultipleResidual i

theorem unaffordable (hu : i ∈ X.claimPending) :
    ∃ K P L, ¬X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i 86 := by
  have hn := (mem_filter.mp hu).2
  unfold Affordable at hn
  push Not at hn
  exact hn

theorem opposite_residual (hn : ¬X.ScarceOpposite i) : X.OppositeResidual i := by
  unfold ScarceOpposite at hn
  push Not at hn
  obtain ⟨T,e,k,I,hd,j,J,hj⟩ := hn
  exact ⟨T,e,k,j,I,hd,J,hj⟩

include h hi

theorem growing_pending (hu : i ∈ X.claimPending) (hr : X.ScarceOpposite i)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.PrimeResidual i ∨ X.GiantResidual i := by
  obtain ⟨K,P,L,hn⟩ := X.unaffordable hu
  rcases X.third_bill h hi K P X.paidSitesAll (X.selectedRule L) A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hn (X.claim_mark K P _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact .inr (X.third_spoke_pending h hi hu A J B H hf)
  exact .inl (X.prime_pending h hi hu (A.common_rule h B H hf J) hr)

theorem narrow_pending (hu : i ∈ X.claimPending) (hr : X.ScarceOpposite i)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.PrimeResidual i ∨ X.GiantResidual i := by
  rcases hp with H|H
  · exact .inr (X.giant_pending h hi hu A hg hb B H)
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    exact .inl (X.prime_pending h hi hu (A.same_rule h B H hg hb J ho) hr)
  obtain ⟨K,P,L,hn⟩ := X.unaffordable hu
  exact False.elim (hn (X.short_marked h hi K P _ _ A hg hb B H hx hr))


theorem claim_obstruction (hu : i ∈ X.claimPending) : X.ClaimObstruction i := by
  by_cases hr : X.ScarceOpposite i
  case neg => exact .inl (X.opposite_residual hr)
  right
  obtain ⟨K,P,L,hn⟩ := X.unaffordable hu
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · have ht := (mem_filter.mp (X.page_pending_sub hw)).1
    exact False.elim (hn (X.outer_claim h hi K P _ _ A (X.all_safe h L ht) hr))
  · exact False.elim (hn (X.fifth_claim h hi K P _ _ A J hb hr))
  · exact .inr (.inr (.inl ⟨⟨_,_,_,_,_,A⟩,X.duo_pending h hi hu A⟩))
  · exact (X.growing_pending h hi hu hr A J ho).imp_right Or.inl
  · exact .inr (.inr (.inr (X.multiple_pending h hi he A hg hu)))
  exact (X.narrow_pending h hi hu hr A hg hb B hp).imp_right Or.inl

end
end Tuza.ColorPlan.RegularIndex


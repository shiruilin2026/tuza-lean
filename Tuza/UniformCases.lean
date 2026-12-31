import Tuza.ShortDirectClaim
import Tuza.DuoUnconditional
import Tuza.TripleLight
import Tuza.MultipleUniform

/-! # A common unconditional budget for the remaining single sites -/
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


include h hi

theorem growing_direct (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.MarkClaim K P D L i (203/2) := by
  obtain ⟨K',P',L',hn⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hn (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact X.duo_claim_mono K P D L
      (X.giant_uniform h hi K P D L (X.third_spoke_pending h hi hu A J B H hf)) (by norm_num)
  have R := A.common_rule h B H hf J
  exact X.pair_and_long K P D L
    (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)) R.payment R.complete le_rfl

theorem narrow_direct (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.MarkClaim K P D L i (203/2) := by
  rcases hp with H|H
  · exact X.duo_claim_mono K P D L
      (X.giant_uniform h hi K P D L (X.giant_pending h hi hu A hg hb B H)) (by norm_num)
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact X.pair_and_long K P D L
      (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)) R.payment R.complete le_rfl
  exact X.duo_claim_mono K P D L (X.short_direct h K P D L A hg hb B hx) (by norm_num)

theorem uniform_claim (hu : i ∈ X.claimPending) : X.MarkClaim K P D L i 107 := by
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · exact X.duo_claim_mono K P D L (X.patterns_direct K P D L A) (by norm_num)
  · exact X.duo_claim_mono K P D L (X.fifth_light h hi K P D L A J hb) (by norm_num)
  · exact X.duo_unconditional h hi K P D L A (X.pending_facts (X.page_pending_sub hw)).2.2.1
  · exact X.duo_claim_mono K P D L (X.growing_direct h hi K P D L hu A J ho) (by norm_num)
  · exact X.duo_claim_mono K P D L (X.multiple_uniform h hi K P D L he A hg) (by norm_num)
  exact X.duo_claim_mono K P D L (X.narrow_direct h hi K P D L hu A hg hb B hp) (by norm_num)

end
end Tuza.ColorPlan.RegularIndex


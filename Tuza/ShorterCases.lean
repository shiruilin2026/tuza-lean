import Tuza.MixedPositive
import Tuza.DuoCrossMix
import Tuza.CrossedSweep

/-! # Blending the costs away from the synchronized long lists -/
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

theorem shorter_growth (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.ThreePrices i (185/2) (185/2) 87 ∨ X.ThreePrices i (397/4) (375/4) 87 := by
  obtain ⟨K',P',L',hfail⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hfail (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact False.elim (hn (X.giant_u hu (X.third_spoke_pending h hi hu A J B H hf)))
  have R := A.common_rule h B H hf J
  exact .inr (X.prime_prices h hi A R)

theorem shorter_single (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.ThreePrices i (185/2) (185/2) 87 ∨ X.ThreePrices i (397/4) (375/4) 87 := by
  rcases hp with H|H
  · exact False.elim (hn (X.giant_u hu (X.giant_pending h hi hu A hg hb B H)))
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact .inr (X.prime_prices h hi A R)
  exact .inl (X.shared_three
    (fun K P _ => X.short_direct h K P _ _ A hg hb B hx)
    (fun K P _ => X.third_bases h K P _ _ A))


theorem blend_shorter (hu : i ∈ X.claimPending)
    (hm : ∀ u v x, X.entry i = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → (C.exteriorBases s(v,x)).card = 0 →
        X.Blend i (55/348) (5/12) (55/6)) :
    X.SweepBlend i (55/348) (5/12) (55/6) := by
  apply X.to_sweep h hi (by norm_num)
  intro hn
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · exact ⟨_,_,_,by norm_num,X.ordinary_prices h hi hu A⟩
  · exact ⟨339/4,339/4,339/4,by norm_num,X.direct_three
      (fun K P Z => X.fifth_light h hi K P _ _ A J hb)⟩
  · exact ⟨_,_,_,by norm_num,X.duo_three_prices h hi A
      (X.pending_facts (X.page_pending_sub hw)).2.2.1⟩
  · rcases X.shorter_growth h hi hu hn A J ho with H|H
    · exact ⟨_,_,_,by norm_num,H⟩
    exact ⟨_,_,_,by norm_num,H⟩
  · by_cases hx : (C.exteriorBases s(v,x)).card = 0
    · exact hm u v x he A hg hx
    exact ⟨_,_,_,by norm_num,X.mixed_positive h hi he A hg (by omega)⟩
  rcases X.shorter_single h hi hu hn A hg hb B hp with H|H
  · exact ⟨_,_,_,by norm_num,H⟩
  exact ⟨_,_,_,by norm_num,H⟩

end
end Tuza.ColorPlan.RegularIndex

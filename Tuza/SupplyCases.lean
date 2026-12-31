import Tuza.SupplyMix

/-! # A table of simultaneous costs at all remaining singles -/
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
theorem supply_growth (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.SupplyPrices i (185/2) (185/2) 87 ∨ X.SupplyPrices i (397/4) (375/4) 76 := by
  obtain ⟨K',P',L',hfail⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hfail (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact False.elim (hn (X.giant_u hu (X.third_spoke_pending h hi hu A J B H hf)))
  have R := A.common_rule h B H hf J
  exact .inr (X.prime_supply h hi R)

theorem supply_single (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.SupplyPrices i (185/2) (185/2) 87 ∨ X.SupplyPrices i (397/4) (375/4) 76 := by
  rcases hp with H|H
  · exact False.elim (hn (X.giant_u hu (X.giant_pending h hi hu A hg hb B H)))
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact .inr (X.prime_supply h hi R)
  exact .inl (X.assist_three (X.shared_three
    (fun K P _ => X.short_direct h K P _ _ A hg hb B hx)
    (fun K P _ => X.third_bases h K P _ _ A)))


theorem supply_cases (hu : i ∈ X.claimPending) :
    X.SupplyMix i (3/22) (23/50) (87/11 + if i ∈ X.matchedSites then 3 else 0) := by
  apply X.supply_three (by split <;> norm_num)
  intro hn hd
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · exact ⟨_,_,_,by split <;> norm_num,X.outer_supply h hi hu A⟩
  · exact ⟨339/4,339/4,339/4,by split <;> norm_num,X.assist_three (X.direct_three
      (fun K P Z => X.fifth_light h hi K P _ _ A J hb))⟩
  · have hX := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    exact ⟨383/4,383/4,80,by split <;> norm_num,X.assist_three (X.shared_three
      (fun K P Z => X.duo_reduced h hi K P Z A hX hd)
      (fun K P _ => X.duo_released h K P _ _ A hX))⟩
  · rcases X.supply_growth h hi hu hn A J ho with H|H
    · exact ⟨_,_,_,by split <;> norm_num,H⟩
    exact ⟨_,_,_,by split <;> norm_num,H⟩

  · by_cases hx : (C.exteriorBases s(v,x)).card = 0
    · rcases X.reserve_zero_cases' h hi he A hg hx with H|H|H
      · exact ⟨_,_,_,by split <;> norm_num,X.assist_three H⟩
      · exact ⟨_,_,_,by split <;> norm_num,X.assist_three H⟩
      exact ⟨399/4,399/4,78,by rw [ite_eq_left H]; norm_num,X.assist_three
        (X.shared_three (fun K P Z => X.multiple_ordinary h hi K P Z he A hg)
          (fun K P _ => X.multiple_bases h K P _ _ he A hg))⟩
    rcases X.positive_cases h hi he A hg (by omega) with H|H
    · exact ⟨_,_,_,by split <;> norm_num,X.assist_three H⟩
    refine ⟨397/4,197/2,125/2,by split <;> norm_num,?_⟩
    intro K P Z
    obtain ⟨ha,hb,hc⟩ := H K P Z
    exact ⟨ha,X.assist_net K P _ _ hb,X.assist_shared K P _ _ hc⟩
  rcases X.supply_single h hi hu hn A hg hb B hp with H|H
  · exact ⟨_,_,_,by split <;> norm_num,H⟩
  exact ⟨_,_,_,by split <;> norm_num,H⟩

end
end Tuza.ColorPlan.RegularIndex

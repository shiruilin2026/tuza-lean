import Tuza.HeadMix

/-! # Local bounds for the comparison with head promises -/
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

theorem head_growth (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.ReservePrices i (185/2) (185/2) 87 ∨
      ∃ T W t, C.PrimeRule (X.entry i) T W e f t := by
  obtain ⟨K',P',L',hfail⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hfail (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact False.elim (hn (X.giant_u hu (X.third_spoke_pending h hi hu A J B H hf)))
  have R := A.common_rule h B H hf J
  exact .inr ⟨_,_,_,R⟩

theorem head_single (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.ReservePrices i (185/2) (185/2) 87 ∨
      ∃ T W t, C.PrimeRule (X.entry i) T W e f t := by
  rcases hp with H|H
  · exact False.elim (hn (X.giant_u hu (X.giant_pending h hi hu A hg hb B H)))
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact .inr ⟨_,_,_,R⟩
  exact .inl (X.reserve_of_supply (X.assist_three (X.shared_three
    (fun K P _ => X.short_direct h K P _ _ A hg hb B hx)
    (fun K P _ => X.third_bases h K P _ _ A))))



omit hi in
theorem ordinary_light (A : C.OuterDesignations (X.entry i))
    (hn : ¬∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U) :
    X.MarkClaim K P D L i (185/2) := by
  rcases A with hp|⟨T,H,_⟩|⟨_,_,_,_,_,_,H,_⟩
  · exact False.elim (hn hp)
  · exact X.no_consent K P D L (H.pay (fun _ => noneAllowed _) (u := -11/2)
      (by rw [units_none]; norm_num)) (by norm_num)
  exact X.direct_M h K P D L H

theorem head_light (hu : i ∈ X.claimPending) (A : C.OuterDesignations (X.entry i))
    (hn : ¬∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U) :
    X.HeadPrices i (185/2) (185/2) 86 := by
  apply X.equal_heads
  apply X.reserve_of_supply
  intro K P Z
  have ha := X.ordinary_light h K P X.paidSitesAll (X.selectedRule Z) A hn
  exact ⟨ha,X.assist_mark K P _ _ ha le_rfl,(X.outer_supply h hi hu A K P Z).2.2⟩



theorem head_cases (hu : i ∈ X.claimPending) :
    X.HeadMix i (7/58) (1/4) (7 + if i ∈ X.matchedSites then 11/2 else 0) := by
  apply X.head_three (by split <;> norm_num)
  intro hn hd
  have hw := X.claim_pending_sub hu
  have hout := X.supply_out hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · by_cases hP : ∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U
    · obtain ⟨T,U,B,E,J⟩ := hP
      refine ⟨_,_,_,?_,X.pair_heads_three h hi hu B E J⟩
      simp only [pairTarget,Bool.false_eq_true,↓reduceIte]
      split_ifs <;> norm_num
    exact ⟨_,_,_,by split <;> norm_num,X.head_light h hi hu A hP⟩
  · exact ⟨339/4,339/4,339/4,by split <;> norm_num,X.equal_heads
      (X.reserve_of_supply (X.assist_three (X.direct_three
        (fun K P Z => X.fifth_light h hi K P _ _ A J hb))))⟩
  · have hX := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    exact ⟨_,_,_,by split <;> norm_num,X.equal_heads (X.reserve_of_duo h hi A hX hd)⟩
  · rcases X.head_growth h hi hu hn A J ho with H|⟨T,W,m,H⟩
    · exact ⟨_,_,_,by split <;> norm_num,X.equal_heads H⟩
    refine ⟨_,_,_,?_,X.prime_heads_three h hi H⟩
    simp only [shortTarget,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> norm_num
  · by_cases hx : (C.exteriorBases s(v,x)).card = 0
    · rcases X.reserve_zero_reduced h hi hout he A hg hx with H|H|⟨hm,H|H⟩
      · exact ⟨_,_,_,by split <;> norm_num,X.equal_heads H⟩
      · exact ⟨_,_,_,by split <;> norm_num,X.equal_heads H⟩
      · exact ⟨_,_,_,by rw [ite_eq_left hm]; norm_num,X.equal_heads H⟩
      exact ⟨_,_,_,by rw [ite_eq_left hm]; norm_num,X.equal_heads H⟩
    rcases X.reserve_positive_cases h hi he A hg hout (by omega) with H|H
    · exact ⟨_,_,_,by split <;> norm_num,X.equal_heads H⟩
    exact ⟨_,_,_,by split <;> norm_num,X.equal_heads H⟩
  rcases X.head_single h hi hu hn A hg hb B hp with H|⟨T,W,m,H⟩
  · exact ⟨_,_,_,by split <;> norm_num,X.equal_heads H⟩
  refine ⟨_,_,_,?_,X.prime_heads_three h hi H⟩
  simp only [shortTarget,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> norm_num

end
end Tuza.ColorPlan.RegularIndex

import Tuza.MultipleReservePrime

/-! # The three prices at each remaining site with the refined order comparisons -/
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
theorem reserve_growth (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.ReservePrices i (185/2) (185/2) 87 ∨ X.ReservePrices i 99 (187/2) 76 := by
  obtain ⟨K',P',L',hfail⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hfail (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact False.elim (hn (X.giant_u hu (X.third_spoke_pending h hi hu A J B H hf)))
  have R := A.common_rule h B H hf J
  exact .inr (X.reserve_prime h hi R)

theorem reserve_single (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.ReservePrices i (185/2) (185/2) 87 ∨ X.ReservePrices i 99 (187/2) 76 := by
  rcases hp with H|H
  · exact False.elim (hn (X.giant_u hu (X.giant_pending h hi hu A hg hb B H)))
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact .inr (X.reserve_prime h hi R)
  exact .inl (X.reserve_of_supply (X.assist_three (X.shared_three
    (fun K P _ => X.short_direct h K P _ _ A hg hb B hx)
    (fun K P _ => X.third_bases h K P _ _ A))))


theorem reserve_cases (hu : i ∈ X.claimPending) :
    X.ReserveMix i (52/399) (650/1463) (3016/399 + if i ∈ X.matchedSites then 11/2 else 0) := by
  apply X.reserve_three (by split <;> norm_num)
  intro hn hd
  have hw := X.claim_pending_sub hu
  have hout := X.supply_out hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · exact ⟨_,_,_,by split <;> norm_num,X.reserve_of_supply (X.outer_supply h hi hu A)⟩
  · exact ⟨339/4,339/4,339/4,by split <;> norm_num,X.reserve_of_supply (X.assist_three (X.direct_three
      (fun K P Z => X.fifth_light h hi K P _ _ A J hb)))⟩
  · have hX := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    exact ⟨_,_,_,by split <;> norm_num,X.reserve_of_duo h hi A hX hd⟩
  · rcases X.reserve_growth h hi hu hn A J ho with H|H
    · exact ⟨_,_,_,by split <;> norm_num,H⟩
    exact ⟨_,_,_,by split <;> norm_num,H⟩
  · by_cases hx : (C.exteriorBases s(v,x)).card = 0
    · obtain ⟨a,b,c,hp,H⟩ := X.reserve_zero_six h hi he A hg hout hx
        (α := 52/399) (β := 650/1463) (by norm_num)
      exact ⟨a,b,c,hp.trans (add_le_add (by norm_num) le_rfl),H⟩
    rcases X.reserve_positive_cases h hi he A hg hout (by omega) with H|H
    · exact ⟨_,_,_,by split <;> norm_num,H⟩
    exact ⟨_,_,_,by split <;> norm_num,H⟩
  rcases X.reserve_single h hi hu hn A hg hb B hp with H|H
  · exact ⟨_,_,_,by split <;> norm_num,H⟩
  exact ⟨_,_,_,by split <;> norm_num,H⟩

end
end Tuza.ColorPlan.RegularIndex

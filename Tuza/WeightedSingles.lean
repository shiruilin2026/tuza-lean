import Tuza.CoverMixture

/-! # An effective excess of ten units per single -/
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

theorem prime_prices (A : C.ThirdGrowth (X.entry i) e f g r)
    (R : C.PrimeRule (X.entry i) T W e f t) :
    X.ThreePrices i (397/4) (375/4) 87 := by
  intro K P Z
  exact ⟨X.prime_alone h K P _ _ R, X.prime_tail_cap h hi K P _ _ R,
    X.shared_partial K P _ _ (X.third_bases h K P _ _ A) le_rfl⟩

theorem giant_prices (A : C.ThirdGrowth (X.entry i) e f g r) (H : X.GiantResidual i) :
    X.ThreePrices i (195/2) (195/2) 87 :=
  X.shared_three (fun K P _ => X.giant_uniform h hi K P _ _ H)
    (fun K P _ => X.third_bases h K P _ _ A)

theorem growth_prices (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.ThreePrices i (195/2) (195/2) 87 ∨ X.ThreePrices i (397/4) (375/4) 87 := by
  obtain ⟨K',P',L',hn⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hn (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact .inl (X.giant_prices h hi A (X.third_spoke_pending h hi hu A J B H hf))
  have R := A.common_rule h B H hf J
  exact .inr (X.prime_prices h hi A R)

theorem short_prices (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.ThreePrices i (195/2) (195/2) 87 ∨ X.ThreePrices i (397/4) (375/4) 87 := by
  rcases hp with H|H
  · exact .inl (X.giant_prices h hi A (X.giant_pending h hi hu A hg hb B H))
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact .inr (X.prime_prices h hi A R)
  exact .inl (X.shared_three
    (fun K P _ => X.duo_claim_mono K P _ _ (X.short_direct h K P _ _ A hg hb B hx) (by norm_num))
    (fun K P _ => X.third_bases h K P _ _ A))

theorem ordinary_prices (hu : i ∈ X.claimPending) (A : C.OuterDesignations (X.entry i)) :
    X.ThreePrices i (203/2) 86 (203/2) := by
  have ht := X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hu))
  intro K P Z
  have hh := X.patterns_direct K P X.paidSitesAll (X.selectedRule Z) A
  exact ⟨hh, X.outer_tail_budget h K P _ _
    (X.outer_ordinary h hi P _ _ A (X.all_safe h Z ht)),X.shared_mark K P _ _ hh le_rfl⟩

theorem weighted_ten (hu : i ∈ X.claimPending) :
    X.Blend i (5/29) (2/5) 10 := by
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · exact ⟨_,_,_,by norm_num,X.ordinary_prices h hi hu A⟩
  · exact ⟨339/4,339/4,339/4,by norm_num,X.direct_three
      (fun K P Z => X.fifth_light h hi K P _ _ A J hb)⟩
  · have hn := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    exact ⟨98,98,80,by norm_num,X.shared_three
      (fun K P Z => X.duo_best h hi K P Z A hn)
      (fun K P Z => X.duo_released h K P _ _ A hn)⟩
  · rcases X.growth_prices h hi hu A J ho with H|H
    · exact ⟨_,_,_,by norm_num,H⟩
    exact ⟨_,_,_,by norm_num,H⟩
  · exact ⟨399/4,399/4,78,by norm_num,X.shared_three
      (fun K P Z => X.multiple_ordinary h hi K P Z he A hg)
      (fun K P Z => X.multiple_bases h K P _ _ he A hg)⟩
  rcases X.short_prices h hi hu A hg hb B hp with H|H
  · exact ⟨_,_,_,by norm_num,H⟩
  exact ⟨_,_,_,by norm_num,H⟩

end
end Tuza.ColorPlan.RegularIndex

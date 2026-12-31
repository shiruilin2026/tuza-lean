import Tuza.HeadCases
/-! # Local comparison outside the two jointly funded classes -/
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

theorem provider_cases (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (hd : ¬C.DuoExpensive (X.entry i)) :
    ∃ a b c : ℝ, (1-3/29-1/3)*(a-86) + (1/3)*(b-86) + (3/29)*(c-86) ≤
      6 + (if i ∈ X.matchedSites then 5 else 0) ∧ X.HeadPrices i a b c := by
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


import Tuza.FineShort
import Tuza.CountedComparison
/-! # Comparison with the net cost of released edges -/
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

theorem counted_cases (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (hd : ¬C.DuoExpensive (X.entry i)) :
    ∃ a b c : ℝ, (1-27/218-3/8)*(a-86) + (3/8)*(b-86) + (27/218)*(c-86) ≤
      594/109 + (if i ∈ X.matchedSites then 5 else 0) ∧ X.HeadPrices i a b c := by
  have hw := X.claim_pending_sub hu
  have hout := X.supply_out hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · by_cases hP : ∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U
    · obtain ⟨T,U,B,E,J⟩ := hP
      refine ⟨_,_,_,?_,X.pair_heads_three h hi hu B E J⟩
      simp only [pairTarget,Bool.false_eq_true,↓reduceIte]
      split_ifs <;> norm_num
    exact ⟨_,_,_,by split <;> norm_num,X.fine_light h hi hu A hP⟩
  · exact ⟨339/4,339/4,339/4,by split <;> norm_num,X.equal_heads
      (X.reserve_of_supply (X.assist_three (X.direct_three
        (fun K P Z => X.fifth_light h hi K P _ _ A J hb))))⟩
  · have hX := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    exact ⟨_,_,_,by split <;> norm_num,X.equal_heads (X.reserve_of_duo h hi A hX hd)⟩
  · obtain ⟨T,W,m,H⟩ := X.fine_growth h hi hu hn A J ho
    refine ⟨_,_,_,?_,X.fine_three h hi H⟩
    simp only [shortTarget,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> norm_num
  · exact X.reserve_fine h hi he A hg hout
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases X.fine_single h hi hu hn A hg hb B hp with H|⟨T,W,m,H⟩
  · exact ⟨_,_,_,by split <;> norm_num,H⟩
  refine ⟨_,_,_,?_,X.fine_three h hi H⟩
  simp only [shortTarget,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> norm_num

end
end Tuza.ColorPlan.RegularIndex




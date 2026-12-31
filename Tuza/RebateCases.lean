import Tuza.ExtraZero
import Tuza.ExtraDuo
import Tuza.FourComparison
import Tuza.MultiplePrimeFineCases
import Tuza.DuoCheapCases
import Tuza.FineShort

/-! # Prices at the weights for the five covers -/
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

theorem rebate_cases (hu : i ∈ X.claimPending) (hn : i ∉ X.uSites)
    (hd : ¬C.DuoExpensive (X.entry i)) :
    ∃ a b d c : ℝ, (1-3199/30487-12552/30487)*(a-86) + (12552/30487-1773/30487)*(b-86) +
      (1773/30487)*(d-86) + (3199/30487)*(c-86) ≤
      140756/30487 + (if i ∈ X.matchedSites then 87566/30487 else 0) ∧ X.FlexPrices i a b d c := by
  have hw := X.claim_pending_sub hu
  have hout := X.supply_out hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · by_cases hP : ∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U
    · obtain ⟨T,U,B,E,J⟩ := hP
      rcases X.block_pair_heads h hi hu B E J with H|H|H|H <;>
        exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_prime H⟩
    exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads (X.fine_light h hi hu A hP)⟩
  · exact ⟨339/4,339/4,339/4,339/4,by split <;> norm_num,X.flex_of_heads (X.equal_heads
      (X.reserve_of_supply (X.assist_three (X.direct_three
        (fun K P Z => X.fifth_light h hi K P _ _ A J hb)))))⟩
  · have hX := (X.pending_facts (X.page_pending_sub hw)).2.2.1
    by_cases hm : i ∈ X.matchedSites
    · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,
        X.flex_of_heads (X.equal_heads (X.reserve_of_duo h hi A hX hd))⟩
    rcases X.extra_duo h hi hu A hd hm with H|H|H
    · exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads H⟩
    · exact ⟨_,_,_,_,by split <;> norm_num,H⟩
    exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_prime H⟩
  · obtain ⟨T,W,m,H⟩ := X.fine_growth h hi hu hn A J ho
    rcases X.prime_fine h hi H with HH|HH|HH <;> exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_prime HH⟩
  · by_cases hx : (C.exteriorBases s(v,x)).card = 0
    · rcases X.reserve_zero_extra h hi he A hg hout hx with H|H|H|⟨hm,H|H|H⟩
      · exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads H⟩
      · exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads H⟩
      · exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads H⟩
      · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,X.flex_of_heads H⟩
      · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,X.flex_of_heads H⟩
      rcases X.extra_matched h hi he A hg hx H with J|J|J|J|J
      · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,X.flex_of_heads J⟩
      · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,X.flex_of_heads J⟩
      · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,X.flex_of_heads J⟩
      · exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,X.flex_of_heads J⟩
      exact ⟨_,_,_,_,by rw [ite_eq_left hm]; norm_num,J⟩
    rcases X.reserve_positive_fine h hi he A hg hout (by omega) with H|H
    · exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads (X.equal_heads H)⟩
    exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads (X.equal_heads H)⟩
  rcases X.fine_single h hi hu hn A hg hb B hp with H|⟨T,W,m,H⟩
  · exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_heads H⟩
  rcases X.prime_fine h hi H with HH|HH|HH <;> exact ⟨_,_,_,_,by split <;> norm_num,X.flex_of_prime HH⟩

end
end Tuza.ColorPlan.RegularIndex



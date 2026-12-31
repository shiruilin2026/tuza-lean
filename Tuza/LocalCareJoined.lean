import Tuza.LocalCarePages

/-! # Local costs of all prepaid classes including independent singles, with tickets from outside -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

include h hi

theorem care_all_local [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat (X.outsiders X.paidSitesAll) R') :
    X.LocalCarePages P K X.paidSitesAll (X.selectedRule L)
      (X.claimList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice + ∑ i ∈ X.outsiders X.paidSitesAll, ((R' i).fee : ℝ))
      19 (packingNumber G + 2 * X.paidSitesAll.card) := by
  obtain ⟨q,hq,hA⟩ := X.main_care_local h hi P K (X.outsiders X.paidSitesAll) R' HF X.outside_scarce L
  refine ⟨fun w => 86 * X.independentSites.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.LocalCare K P X.mainGroup (X.selectedRule L w)
      (X.claimList (X.outsiders X.paidSitesAll) R') (q w)
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
    obtain ⟨A,Q,u,hl,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,u,hl,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care_local h P K (X.independent_team_local h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  obtain ⟨A,Q,u,hl,hp,hc,hr⟩ := H'
  refine ⟨A,Q,u,hl.relax (by decide) ?_,hp,hc,hr⟩
  rw [X.all_card,Nat.cast_add]
  linarith only [X.main_team_terms,Nat.cast_nonneg (α := ℝ) X.independentSites.card]

end
end Tuza.ColorPlan.RegularIndex


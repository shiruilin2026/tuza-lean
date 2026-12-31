import Tuza.CarePages

/-! # All prepaid classes including independent singles, with tickets from outside -/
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

def mainPrice : ℝ :=
  169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
    86 * X.shortMembers.card) + 86 * X.independentSites.card

theorem outside_scarce : ∀ i ∈ X.outsiders X.paidSitesAll, X.entry i ∉ C.scarceSites :=
  fun _ hu hs => (mem_filter.mp hu).2 (mem_union_left _ (mem_union_right _ (mem_union_left _ hs)))

include h hi

theorem care_all [Nonempty V] (L : C.KLabels X.shortMembers)
    (HF : X.Flat (X.outsiders X.paidSitesAll) R') :
    X.CarePages P K X.paidSitesAll (X.selectedRule L)
      (X.claimList (X.outsiders X.paidSitesAll) R')
      (X.mainPrice + ∑ i ∈ X.outsiders X.paidSitesAll, ((R' i).fee : ℝ)) := by
  obtain ⟨q,hq,hA⟩ := X.main_care h hi P K (X.outsiders X.paidSitesAll) R' HF X.outside_scarce L
  refine ⟨fun w => 86 * X.independentSites.card + q w,?_,?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    unfold mainPrice
    linarith only [hq]
  intro w
  have H : X.CareTeam K P X.mainGroup (X.selectedRule L w)
      (X.claimList (X.outsiders X.paidSitesAll) R') (q w) := by
    obtain ⟨A,Q,hp,hc,hR⟩ := hA w
    refine ⟨A,Q,hp,hc,?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb,U,f,r,J,he,hL,hu,hnd,hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb,U,f,r,J,he,⟨hs,hL⟩,hu,hnd,hq⟩
  have H' := X.join_care h P K (X.independent_team h hi P K) H
    (fun _ _ _ _ _ _ h => h.elim)
  simp only [false_or] at H'
  rw [union_comm] at H'
  exact H'

end
end Tuza.ColorPlan.RegularIndex

import Tuza.LocalPageTeam
import Tuza.LocalIndependent
import Tuza.PageSelection
import Tuza.LocalComparison

/-! # The local heads bill for all selected sites, with actual common draws -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)}

include h hi

theorem selected_prices_local (L : C.KLabels X.shortMembers)
    (hi' : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalPageBill P X.paidSitesAll (X.selectedRule L) i (X.pagePrice i) 21 1 := by
  classical
  have hb := X.page_constant_local P _ (X.selectedRule L)
    (X.contribute_price_local h hi P X.paidSitesAll i)
  unfold pagePrice
  split
  · rename_i he
    rcases le_total (86:ℝ) (X.poolPrice X.paidSitesAll i) with hl|hl
    · rw [min_eq_left hl]
      exact (X.page_ordinary_local h hi P _ _ he
        (X.all_safe h L hi')).relax le_rfl (by decide) le_rfl
    rwa [min_eq_right hl]
  exact hb

theorem combined_pages_local [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K X.paidSitesAll (X.selectedRule L)
      (169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
        86 * X.shortMembers.card) + 86 * X.independentSites.card)
      19 (packingNumber G + 2 * X.paidSitesAll.card) := by
  obtain ⟨q, hq, hA⟩ := X.main_pages_local h hi P K L
  refine ⟨fun w => q w + 86 * X.independentSites.card, ?_, ?_⟩
  · rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add hq le_rfl
  intro w
  have H : X.LocalTeam K P X.mainGroup (X.selectedRule L w) (q w)
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card)) := by
    obtain ⟨A, Q, u, hl, hp, hR⟩ := hA w
    refine ⟨A, Q, u, hl, hp, ?_⟩
    intro b σ c S hs T e k I hd hn ha
    obtain ⟨hb, U, f, r, J, he, hL, hu, hnd, hq⟩ := hR b σ c S hs T e k I hd hn ha
    exact ⟨hb, U, f, r, J, he, ⟨hs, hL⟩, hu, hnd, hq⟩
  have H' := X.union_team_local h P K H (X.independent_team_local h hi P K)
    (fun _ _ _ _ _ _ _ h => h)
  simp only [or_false] at H'
  refine H'.relax le_rfl (by decide) ?_
  rw [X.all_card, Nat.cast_add]
  linarith only [X.main_team_terms, Nat.cast_nonneg (α := ℝ) X.independentSites.card]

include P in
theorem page_selected_local [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3 / 2 * X.fanMembers.card ≤
       86 * (singleCount F : ℝ) + (X.pageGap + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨A, R, hA, hl, hp⟩ := X.page_solution_local h hi P K X.paidSitesAll
    (X.selectedRule L) (q := X.pagePrice) X.all_sub (X.combined_pages_local h hi P K L)
    (fun i ho => X.selected_prices_local h hi P L ho) le_rfl (by norm_num)
  refine ⟨A, R, hA, hl, ?_⟩
  rw [X.all_card, X.main_card, Nat.cast_add, Nat.cast_add, Nat.cast_add] at hp
  linarith only [hp, X.page_shortfall h hi]

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr

theorem selected_page_bonus :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 ≤
    392 * (packingNumber G : ℝ) + X.pageGap := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A, R, hA, hl, hw⟩ := X.page_selected_local N.optimal hi P K
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr, Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc, hw, hs]

end
end Tuza.NormalBlocks

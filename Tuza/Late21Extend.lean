import Tuza.Late21Debt

/-! # Incorporating late clients into the covering estimate -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {E U : Finset (Edges V)} {q n δ : ℝ} {J : Type*} [Fintype J]
    (R : J → C.Short19Request) (A : LatePair.RequestAccount C E U q n)
    (ho : Disjoint E C.scarceSites) (hs : ∀ T ∈ U, ∃ j, (R j).contact = T)
    (he : E ⊆ X.residual19.image X.entry)
    (hn : n ≤ 2 * E.card) (hq : q + 12 * Fintype.card J + δ ≤ 86 * E.card)
include h hi A ho hs he hn hq

theorem combined21 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.totalAfter21 E) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        (86 * E.card - δ + 82 * X.zGroup19.card + 151/2 * X.dGroup19.card) +
        86 * X.independentSites.card)
      19 (packingNumber G + 2 * (X.totalAfter21 E).card) := by
  obtain ⟨p,hp,hA⟩ := X.settle_clients21 h hi P K X.zChoice19 X.dChoice19 R A ho hs L
  refine ⟨fun w => p w + 86 * X.independentSites.card,?_,fun w => ?_⟩
  · rw [expect_add_distrib,Fintype.expect_const]
    linarith only [hp,hq]
  have H := X.union_team_local h P K (hA w) (X.independent_team_local h hi P K)
    (fun _ _ _ _ _ _ _ h => h)
  simp only [or_false] at H
  rw [X.cardAfter21 h hi E he,X.totalCard19,X.all_card,totalAfter21,paidSitesAll,union_right_comm]
  refine H.relax le_rfl (by decide) ?_
  simp only [Nat.cast_add]
  linarith only [X.main_team_terms,hn,Nat.cast_nonneg (α := ℝ) X.independentSites.card,
    Nat.cast_nonneg (α := ℝ) X.zGroup19.card, Nat.cast_nonneg (α := ℝ) X.dGroup19.card]

include P in
theorem extend21 [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3 / 2 * X.fanMembers.card + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card + δ ≤
       86 * (singleCount F : ℝ) + (X.debt21 E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨D, B, hD, hl, hp⟩ := X.page_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.pagePrice) (X.subAfter21 h hi E he)
    (X.combined21 h hi P K R A ho hs he hn hq L)
    (fun i hh => X.other19 h hi P L hh) le_rfl (by norm_num)
  refine ⟨D,B,hD,hl,?_⟩
  rw [X.cardAfter21 h hi E he,X.totalCard19,X.all_card,X.main_card] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.decrease21 h hi E he]

end RegularIndex
end
end Tuza.ColorPlan

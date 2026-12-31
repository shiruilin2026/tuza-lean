import Tuza.Extend21Credit

/-! # Simultaneous installation retaining the five-contact savings on outsiders -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable [Nonempty V] {E : Finset (Edges V)} (he : X.lateClients ⊆ E) 
variable {I J : Type*} [Fintype I] [Fintype J] {δ : ℝ}

include h hi he in
theorem Registered21.fifth_solution (A : X.Registered21 E δ I J)
    (hd : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card + 5/4 * (X.fifthSites21 E).card ≤
       86 * (singleCount F : ℝ) + (X.reducedAfter21 E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L',U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected E hd]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.fifthCharge21 E)
    (fun i hu => X.claim_expand h P K L (X.fifth_prices21 h hi E K P L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.fifthCharge21 E) (X.wideSub19 E hd)
    (fun R' HF => X.unified_mixed_full h hi P K R' Y L' hy E hd ha hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 E hd,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.fifth_balance21 E,X.reduced_balance21 he,X.wide_shortfall19 h hi E hd]


variable (X : C.RegularIndex)

include h hi in
theorem fifthSolution21 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        X.creditGZD19 + 10 * (X.discounted X.paidGZD19).card + 5/4 * (X.fifthSites21 X.paidGZD19).card ≤
       86 * (singleCount F : ℝ) + (X.reducedAfter21 X.paidGZD19 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) :=
  ((X.registeredGZ21 h hi).combine (X.fresh_registered19 h _) (X.fresh_disjoint19 _)).fifth_solution
    h hi (X.prior_included21.trans subset_union_left)  (union_subset (X.domainGZ21 h hi)
      ((X.fresh_sub19 _).trans (image_mono _ (X.residual_sub19 h hi)))) P K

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

include N hb hm hi

theorem fifthGZD_bills21 :
    PaperBills G (B ∪ O) (X.reducedAfter21 X.paidGZD19 - (10 * (X.discounted X.paidGZD19).card +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card +
      4 * X.zSites19.card + 21/2 * X.dSites19.card + X.creditGZD19 +
      5/4 * (X.fifthSites21 X.paidGZD19).card) -
      44 * ((C.release.card : ℝ) + (inputless G O B).card - (supplement G (B ∪ O)).card)) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hp⟩ := X.fifthSolution21 N.optimal hi P K
  apply N.repair_bills hb hm K X hi A R hA hl
  linarith only [hp]

include hr

theorem fifthGZD_count21 :
    1920 * coveringNumber G + 1536 * deficit (triangles G) + 3 * jointCreditGZD19 O B X +
      52 * X.kCount21 + 15 * (X.fifthSites21 X.paidGZD19).card ≤ 4704 * packingNumber G + 3 * X.unitsAfter21 X.paidGZD19 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  apply (Nat.cast_le (α := ℝ)).mp
  unfold jointCreditGZD19
  push_cast [Nat.cast_sub hd]
  linarith only [(N.fifthGZD_bills21 hb hm hi X).estimate,
    (X.units_bound21 X.paidGZD19).1,X.kCredit21]

theorem fifthGZD_round21 (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤ 95 + 3 * jointCreditGZD19 O B X + 52 * X.kCount21 + 15 * (X.fifthSites21 X.paidGZD19).card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.fifthGZD_count21 hb hm hi X hr
  omega

theorem fifthGZD_funded21 (hc : 3 * X.unitsAfter21 X.paidGZD19 ≤ 3 * jointCreditGZD19 O B X + 52 * X.kCount21 + 15 * (X.fifthSites21 X.paidGZD19).card) :
    PaperBills G (B ∪ O) 0 := by
  have hd := N.supplement_bound
  rw [← hr] at hd
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  unfold jointCreditGZD19 at ha
  push_cast [Nat.cast_sub hd] at ha
  apply (N.fifthGZD_bills21 hb hm hi X).mono
  linarith only [ha,(X.units_bound21 X.paidGZD19).1,X.kCredit21]

end
end Tuza.NormalBlocks


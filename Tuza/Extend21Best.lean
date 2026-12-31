import Tuza.Extend21Four
import Tuza.Extend19Improvement
import Tuza.DetachedBills

/-! # Common pricing for exterior, four-contact and detached sites -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (Z : C.KLabels X.shortMembers)
    (E : Finset (Edges V))

def bestUnits21 (i : Fin (singleCount F)) := min (X.narrowUnits21 i) (X.edgeUnits i)
def bestDebit21 (i : Fin (singleCount F)) : ℝ :=
  min (X.poolPrice X.paidSitesAll i - 86) ((X.bestUnits21 i : ℝ)/4)

def bestAfter21 := ∑ i ∈ X.openClaims E, X.bestDebit21 i
def bestCount21 := ∑ i ∈ X.openClaims E, X.bestUnits21 i


theorem best_bounds21 : 4 * X.bestAfter21 E ≤ X.bestCount21 E ∧
    X.bestCount21 E ≤ X.narrowCount21 E ∧ X.bestCount21 E ≤ X.edgeTotal E := by
  refine ⟨?_,sum_le_sum fun i _ => min_le_left _ _,sum_le_sum fun i _ => min_le_right _ _⟩
  rw [bestAfter21,bestCount21,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun i _ => by
    linarith only [show X.bestDebit21 i ≤ (X.bestUnits21 i : ℝ)/4 from min_le_right _ _]

theorem best_failure21 (hx : 62 < X.bestUnits21 i) :
    IsAnchor G (X.entry i) ∧ 18 < C.cutWidth21 (X.entry i) ∧
    9 < (C.activeContacts21 (X.entry i)).card ∧ 21 < (contactVertices G (X.entry i)).card ∧
    ¬X.ShortPaymentPair i := by
  obtain ⟨hn,he⟩ := lt_min_iff.mp hx
  refine ⟨?_,X.narrow_failure21 hn⟩
  by_contra ha
  rw [edgeUnits,ite_eq_right ha] at he
  exact he.not_ge (min_le_left _ _)

variable [Nonempty V]

def bestCharge21 (i : Fin (singleCount F)) : ℝ :=
  if i ∈ X.openClaims E then 86 + X.bestDebit21 i else X.fifthCharge21 E i

include h hi
variable (he : X.lateClients ⊆ E)
include he

theorem best_prices21 (ho : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (X.bestCharge21 E i) := by
  unfold bestCharge21
  split
  · rename_i hx
    have hu := X.after_outstanding21 he hx
    unfold bestDebit21 bestUnits21
    rcases le_total (X.narrowUnits21 i) (X.edgeUnits i) with ht|ht
    · rw [min_eq_left ht]
      have H := X.narrow_prices21 h hi K P Z E he ho
      rw [narrowCharge21,ite_eq_left hx] at H
      exact H
    rw [min_eq_right ht]
    have H := X.edge_prices h hi K P Z ho
    rw [edgeCharge,ite_eq_left hu] at H
    exact H
  exact X.fifth_prices21 h hi E K P Z ho

theorem best_balance21 :
    X.balanceGap (X.totalAfter21 E) (X.bestCharge21 E) + X.reducedAfter21 E =
    X.balanceGap (X.totalAfter21 E) (X.fifthCharge21 E) + X.bestAfter21 E := by
  have hs : X.openClaims E ⊆ X.outsiders (X.totalAfter21 E) := by
    rw [X.otherAfter21]
    intro i hu
    have hm := X.outstanding_out (X.after_outstanding21 he hu)
    rw [X.otherAfter21] at hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp (X.openClaims_after E hu)).2⟩
  have h₁ : ∀ i ∈ X.outsiders (X.totalAfter21 E) \ X.openClaims E,
      X.bestCharge21 E i - 86 = X.fifthCharge21 E i - 86 := by
    intro i hi
    rw [bestCharge21,ite_eq_right (mem_sdiff.mp hi).2]
  have h₂ : ∀ i ∈ X.openClaims E, X.bestCharge21 E i - 86 = X.bestDebit21 i :=
    fun i hi => by simp [bestCharge21,hi]
  have h₃ : ∀ i ∈ X.openClaims E, X.fifthCharge21 E i - 86 = X.reducedDebit i := by
    intro i hu
    have hn : i ∉ X.fifthSites21 E := by
      intro hh
      obtain ⟨_,e,f,g,r,t,A,J,hb⟩ := mem_filter.mp hh
      exact hb.ne_empty (X.no_fifth21 h hi (mem_sdiff.mp hu).1 A J)
    simp [fifthCharge21,hn,reducedCharge,X.after_outstanding21 he hu]
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.bestCharge21 E i - 86) hs,
    ← sum_sdiff (f := fun i => X.fifthCharge21 E i - 86) hs,
    sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃]
  unfold bestAfter21 reducedAfter21
  ring

end
end Tuza.ColorPlan.RegularIndex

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
theorem OpenRegister19.best_solution (A : X.OpenRegister19 E δ I J)
    (hd : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card + 5/4 * (X.fifthSites21 E).card ≤
       86 * (singleCount F : ℝ) + (X.bestAfter21 E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L',U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected E hd]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.bestCharge21 E)
    (fun i hu => X.claim_expand h P K L (X.best_prices21 h hi K P L E he (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.bestCharge21 E) (X.wideSub19 E hd)
    (fun R' HF => X.open_mixed19 h hi P K R' Y L' hy E hd ha hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 E hd,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.best_balance21 h hi E he,X.fifth_balance21 E,X.reduced_balance21 he,X.wide_shortfall19 h hi E hd]



end
end Tuza.ColorPlan.RegularIndex

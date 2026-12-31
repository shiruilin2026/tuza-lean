import Tuza.Extend21Witness
import Tuza.PolicyExcess

/-! # Direct payments for all surviving four-contact and simple one-contact cases -/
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


def Plain87 (i : Fin (singleCount F)) : Prop :=
  (∃ T, C.PatternO (X.entry i) T) ∨
  ∃ e f g r p, C.ThirdGrowth (X.entry i) e f g r ∧ C.fullTriangles g = ∅ ∧
    C.baseTriangles f = ∅ ∧ C.Primary f p r

def simpleSites := (X.openClaims E).filter X.Plain87
def directUnits (i : Fin (singleCount F)) := if X.Plain87 i then 4 else X.bestUnits21 i
def directDebit (i : Fin (singleCount F)) : ℝ :=
  min (X.poolPrice X.paidSitesAll i - 86) ((X.directUnits i : ℝ)/4)
def directAfter := ∑ i ∈ X.openClaims E, X.directDebit i
def directUnitsSum := ∑ i ∈ X.openClaims E, X.directUnits i

theorem direct_after_le : X.directAfter E ≤ X.bestAfter21 E := by
  refine sum_le_sum fun i _ => min_le_min le_rfl (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ?_) (by norm_num))
  unfold directUnits
  split
  · exact le_trans (by decide : 4 ≤ 26) (X.best_floor21 i)
  exact le_rfl

theorem direct_bound :
    4 * X.directAfter E + 22 * (X.simpleSites E).card ≤ (X.bestCount21 E : ℝ) := by
  have hs : 4 * X.directAfter E ≤ (X.directUnitsSum E : ℝ) := by
    rw [directAfter,directUnitsSum,mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => by
      linarith only [show X.directDebit i ≤ (X.directUnits i : ℝ)/4 from min_le_right _ _]
  have ht : 22 * (X.simpleSites E).card =
      ∑ i ∈ X.openClaims E, if X.Plain87 i then (22:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  have hu : X.directUnitsSum E + 22 * (X.simpleSites E).card ≤ X.bestCount21 E := by
    rw [ht,directUnitsSum,bestCount21,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := X.best_floor21 i
    unfold directUnits
    split_ifs <;> omega
  exact (add_le_add_left hs _).trans (by exact_mod_cast hu)

variable [Nonempty V]

omit [Nonempty V] in
include h hi in
theorem simple_of_triple (hu : i ∈ X.openClaims (X.withFour21 E))
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t) :
    i ∈ X.simpleSites (X.withFour21 E) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := X.four_witness21 h hi E hu A J
  exact mem_filter.mpr ⟨hu,.inl ⟨_,H⟩⟩

def directCharge (i : Fin (singleCount F)) : ℝ :=
  if i ∈ X.openClaims E then 86 + X.directDebit i else X.fifthCharge21 E i

include h hi
variable (he : X.lateClients ⊆ E)
include he

theorem direct_prices (ho : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (X.directCharge E i) := by
  have H := X.best_prices21 h hi K P Z E he ho
  unfold directCharge
  unfold bestCharge21 at H
  split
  · rename_i hx
    rw [ite_eq_left hx] at H
    unfold directDebit directUnits
    split
    · rename_i hs
      have ha : X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i 87 := by
        rcases hs with ⟨_,A⟩|⟨_,_,_,_,_,A,hg,hf,B⟩
        · exact X.plain_four K P _ _ A
        exact X.plain_short h K P _ _ A hg hf B
      rcases le_total (X.poolPrice X.paidSitesAll i - 86) (((4:ℕ) : ℝ)/4) with hl|hl
      · rw [min_eq_left hl]
        exact H.mono (by exact add_le_add_right (min_le_left _ _) _)
      rw [min_eq_right hl]
      exact ha.mono (by norm_num)
    exact H
  rename_i hn
  rwa [ite_eq_right hn] at H

theorem direct_balance :
    X.balanceGap (X.totalAfter21 E) (X.directCharge E) + X.reducedAfter21 E =
    X.balanceGap (X.totalAfter21 E) (X.fifthCharge21 E) + X.directAfter E := by
  have hs : X.openClaims E ⊆ X.outsiders (X.totalAfter21 E) := by
    rw [X.otherAfter21]
    intro i hu
    have hm := X.outstanding_out (X.after_outstanding21 he hu)
    rw [X.otherAfter21] at hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp (X.openClaims_after E hu)).2⟩
  have h₁ : ∀ i ∈ X.outsiders (X.totalAfter21 E) \ X.openClaims E,
      X.directCharge E i - 86 = X.fifthCharge21 E i - 86 := by
    intro i hi
    rw [directCharge,ite_eq_right (mem_sdiff.mp hi).2]
  have h₂ : ∀ i ∈ X.openClaims E, X.directCharge E i - 86 = X.directDebit i :=
    fun i hi => by simp [directCharge,hi]
  have h₃ : ∀ i ∈ X.openClaims E, X.fifthCharge21 E i - 86 = X.reducedDebit i := by
    intro i hu
    have hn : i ∉ X.fifthSites21 E := by
      intro hh
      obtain ⟨_,e,f,g,r,t,A,J,hb⟩ := mem_filter.mp hh
      exact hb.ne_empty (X.no_fifth21 h hi (mem_sdiff.mp hu).1 A J)
    simp [fifthCharge21,hn,reducedCharge,X.after_outstanding21 he hu]
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.directCharge E i - 86) hs,
    ← sum_sdiff (f := fun i => X.fifthCharge21 E i - 86) hs,
    sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃]
  unfold directAfter reducedAfter21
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
theorem OpenRegister19.direct_solution (A : X.OpenRegister19 E δ I J)
    (hd : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card + 5/4 * (X.fifthSites21 E).card ≤
       86 * (singleCount F : ℝ) + (X.directAfter E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L',U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected E hd]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.directCharge E)
    (fun i hu => X.claim_expand h P K L (X.direct_prices h hi K P L E he (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.directCharge E) (X.wideSub19 E hd)
    (fun R' HF => X.open_mixed19 h hi P K R' Y L' hy E hd ha hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 E hd,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.direct_balance h hi E he,X.fifth_balance21 E,X.reduced_balance21 he,X.wide_shortfall19 h hi E hd]



end
end Tuza.ColorPlan.RegularIndex


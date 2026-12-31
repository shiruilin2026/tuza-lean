import Tuza.PlainBills

/-! # A sufficient count condition and remaining obstructions to the manuscript -/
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



def unresolved := X.openClaims E \ X.simpleSites E

theorem direct_split :
    X.directUnitsSum E = 4 * (X.simpleSites E).card + ∑ i ∈ X.unresolved E, X.bestUnits21 i := by
  have hs : X.simpleSites E ⊆ X.openClaims E := filter_subset _ _
  rw [directUnitsSum,← sum_sdiff (f := X.directUnits) hs,add_comm]
  congr 1
  · rw [sum_congr rfl (show ∀ i ∈ X.simpleSites E, X.directUnits i = 4 from
      fun i hi => ite_eq_left (mem_filter.mp hi).2),sum_const,smul_eq_mul,mul_comm]
  apply sum_congr rfl
  intro i hu
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hu
  exact ite_eq_right (fun h => hn (mem_filter.mpr ⟨ho,h⟩))

theorem direct_units_bound :
    4 * X.directAfter E ≤ (X.directUnitsSum E : ℝ) := by
  rw [directAfter,directUnitsSum,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun i _ => by
    linarith only [show X.directDebit i ≤ (X.directUnits i : ℝ)/4 from min_le_right _ _]

include h hi in
theorem unresolved_no_triple (hu : i ∈ X.unresolved (X.withFour21 E))
    (A : C.TripleOne (X.entry i) e f g r t) : ¬ C.BaseKey f t :=
  fun J => (mem_sdiff.mp hu).2 (X.simple_of_triple h hi E (mem_sdiff.mp hu).1 A J)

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


variable (all : Bool)


open ColorPlan.RegularIndex
include hr
omit hb hm hi in
theorem net_counts :
    netExcess O B X ≤ (12 * (X.directUnitsSum (X.paidFour21 all) : ℝ) +
      87 * (X.extHard19 X.paidGZD19 all).card - 3 * creditExt19 O B X all -
      X.bonusFour21 all)/48 := by
  have he : netExcess O B X ≤ plainExcess O B X all := by
    cases all
    · exact min_le_left _ _
    exact min_le_right _ _
  refine he.trans ?_
  have hd := N.supplement_bound
  rw [← hr] at hd
  unfold plainExcess creditExt19 bonusFour21 creditFour21
  push_cast [Nat.cast_sub hd]
  linarith only [X.direct_units_bound (X.paidFour21 all),X.sharedCredit_exact,
    X.ext_saving19 X.paidGZD19 all,X.four_saving21 (X.paidExt19 all)]

theorem net_obstruction_counts (hh : ¬Bound49 G) :
    385 + 6144 * deficit (triangles G) + 3 * creditExt19 O B X all + X.bonusFour21 all ≤
      12 * X.directUnitsSum (X.paidFour21 all) + 87 * (X.extHard19 X.paidGZD19 all).card := by
  have hs := N.net_obstruction hb hm hi X hh
  have hc := N.net_counts X hr all
  suffices 384 + 6144 * deficit (triangles G) + 3 * creditExt19 O B X all + X.bonusFour21 all <
      12 * X.directUnitsSum (X.paidFour21 all) + 87 * (X.extHard19 X.paidGZD19 all).card by omega
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith only [hs,hc]

theorem net_funded_counts
    (hc : 12 * X.directUnitsSum (X.paidFour21 all) + 87 * (X.extHard19 X.paidGZD19 all).card ≤
      3 * creditExt19 O B X all + X.bonusFour21 all) : PaperBills G (B ∪ O) 0 := by
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at ha
  exact N.net_funded hb hm hi X (by linarith only [ha,N.net_counts X hr all])

theorem net_small
    (hu : X.unresolved (X.paidFour21 all) = ∅)
    (hc : 4 * (X.simpleSites (X.paidFour21 all)).card + 7 * (X.extHard19 X.paidGZD19 all).card ≤ 32) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have H := N.net_counts X hr all
  rw [X.direct_split,hu,sum_empty,add_zero,ext_credit_eq19] at H
  have ha := (Nat.cast_le (α := ℝ)).mpr hc
  have he := (Nat.cast_le (α := ℝ)).mpr (X.ext_hard_count19 all)
  push_cast at H ha
  simpa using N.net_integer hb hm hi X (n := 0) (by
      push_cast
      linarith only [H,ha,he,Nat.cast_nonneg (α := ℝ) (X.extOutside19 X.paidGZD19 all).card,
        Nat.cast_nonneg (α := ℝ) (jointCreditGZD19 O B X),Nat.cast_nonneg (α := ℝ) (X.bonusFour21 all)])

end
end Tuza.NormalBlocks


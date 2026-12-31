import Tuza.Extend21Cover
import Tuza.WeightBills

/-! # The additional credits can be retained in the weighted comparison -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) (E : Finset (Edges V))

theorem best_floor21 (i) : 26 ≤ X.bestUnits21 i := by
  have he := X.ext_floor19 i
  have hs : 26 ≤ X.smallFee i := by unfold smallFee;split_ifs <;> decide
  unfold bestUnits21 narrowUnits21 edgeUnits
  split_ifs <;> omega

theorem four_count21 :
    X.bestCount21 (X.withFour21 E) + 26 * (X.fourSites21 E).card ≤ X.bestCount21 E := by
  have hs : X.fourSites21 E ⊆ X.openClaims E := filter_subset _ _
  have hsub : X.openClaims (X.withFour21 E) ⊆ X.openClaims E \ X.fourSites21 E := by
    intro i hu
    obtain ⟨ho,hn⟩ := X.four_open21 E hu
    exact mem_sdiff.mpr ⟨ho,fun hd => hn (mem_filter.mp hd).2⟩
  have hx := sum_le_sum (s := X.fourSites21 E) (fun i _ => X.best_floor21 i)
  simp only [sum_const,smul_eq_mul,mul_comm _ 26] at hx
  exact (Nat.add_le_add (sum_le_sum_of_subset hsub) hx).trans (sum_sdiff hs).le

variable [Nonempty V] (all : Bool)

theorem best_count21 :
    X.bestCount21 (X.paidFour21 all) + 26 * (X.fourSites21 (X.paidExt19 all)).card +
    26 * (X.extSites19 X.paidGZD19 all).card ≤ X.bestCount21 X.paidGZD19 := by
  have hs : X.extSites19 X.paidGZD19 all ⊆ X.openClaims X.paidGZD19 := filter_subset _ _
  have hx := sum_le_sum (s := X.extSites19 X.paidGZD19 all) (fun i _ => X.best_floor21 i)
  simp only [sum_const,smul_eq_mul,mul_comm _ 26] at hx
  refine (Nat.add_le_add (X.four_count21 (X.paidExt19 all)) hx).trans ?_
  rw [bestCount21,X.ext_remainder19]
  exact (sum_sdiff hs).le

def extraPaid21 : ℕ :=
  384 * (X.fourSites21 (X.paidExt19 all)).card +
  60 * (X.fifthSites21 (X.paidFour21 all)).card +
  228 * (X.extSites19 X.paidGZD19 all).card +
  57 * (X.extOutside19 X.paidGZD19 all).card

def heavyNarrow21 := (X.openClaims X.paidGZD19).filter fun i =>
  IsAnchor G (X.entry i) ∧ 21 < (contactVertices G (X.entry i)).card ∧
    ¬X.ShortPaymentPair i ∧ C.cutWidth21 (X.entry i) ≤ 18

theorem heavy_saving21 :
    X.bestCount21 X.paidGZD19 + 65 * X.heavyNarrow21.card ≤ X.edgeTotal X.paidGZD19 := by
  have hs : X.heavyNarrow21 ⊆ X.openClaims X.paidGZD19 := filter_subset _ _
  have ht : 65 * X.heavyNarrow21.card =
      ∑ i ∈ X.openClaims X.paidGZD19, if i ∈ X.heavyNarrow21 then (65:ℕ) else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hs,sum_const,smul_eq_mul,mul_comm]
  rw [ht,bestCount21,edgeTotal,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  split
  · rename_i hm
    obtain ⟨_,ha,hv,hp,hw⟩ := mem_filter.mp hm
    have hn : i ∉ X.openPairs := fun HH => hp (X.fallback_open HH)
    rw [edgeUnits,ite_eq_left ha,fallbackUnits,ite_eq_right (fun h => hv.not_ge h.1),
      ite_eq_right hp]
    have hl : X.narrowUnits21 i ≤ 55 := by
      rw [narrowUnits21,ite_eq_left ⟨hw,hn⟩]
      exact (min_le_left _ _).trans (X.fee_le i)
    exact Nat.add_le_add_right ((min_le_left _ _).trans hl) _
  exact min_le_right _ _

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
include hr

theorem retained_excess21 :
    PaperBills G (B ∪ O) ((12 * (X.bestCount21 X.paidGZD19 : ℝ) -
      12 * jointCreditGZD19 O B X - 4 * X.jointBonus - X.extraPaid21 all)/48) := by
  apply (N.four_excess21 hb hm hi X hr all).mono
  rw [ext_credit_eq19]
  unfold ColorPlan.RegularIndex.debtFour21 ColorPlan.RegularIndex.bonusFour21
    ColorPlan.RegularIndex.extraPaid21
  have hh := (Nat.cast_le (α := ℝ)).mpr (X.ext_hard_count19 all)
  have hc := (Nat.cast_le (α := ℝ)).mpr (X.best_count21 all)
  push_cast at hc ⊢
  linarith only [hh,hc]

theorem weighted_excess21 :
    PaperBills G (B ∪ O) ((24 * (packingWeight G : ℝ) - 780 * X.heavyNarrow21.card -
      12 * jointCreditGZD19 O B X - 4 * X.jointBonus - X.extraPaid21 all)/48) := by
  apply (N.retained_excess21 hb hm hi X hr all).mono
  have hc := (Nat.cast_le (α := ℝ)).mpr (X.heavy_saving21.trans (X.packing_debit N.optimal hi))
  push_cast at hc
  linarith only [hc]

theorem weighted_obstruction21 (h : ¬ Bound49 G) :
    385 + 6144 * deficit (triangles G) + 12 * jointCreditGZD19 O B X + 4 * X.jointBonus +
      X.extraPaid21 all + 780 * X.heavyNarrow21.card ≤ 24 * packingWeight G := by
  have hh := N.four_obstruction21 hb hm hi X hr all h
  rw [ext_credit_eq19] at hh
  unfold ColorPlan.RegularIndex.debtFour21 ColorPlan.RegularIndex.bonusFour21 at hh
  unfold ColorPlan.RegularIndex.extraPaid21
  have hc := X.heavy_saving21.trans (X.packing_debit N.optimal hi)
  have := X.best_count21 all
  have := X.ext_hard_count19 all
  omega

end
end Tuza.NormalBlocks

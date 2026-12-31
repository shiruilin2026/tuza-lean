import Tuza.Close19Bills
import Tuza.Unified18Address
import Tuza.RemainingBudget

/-! # Hard exterior requests with a remaining shortfall

Only a large C recipient with a single red label can outspend the
guaranteed base allowance. Distinct requests in this exceptional
family reach distinct recipients.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)




open MixedReceipts
variable [Nonempty V] (X : C.RegularIndex) (all : Bool)


open KRequest19 (batch scarce rebateAt rebate)
variable (Y : C.ScarceTable)

def exteriorBook19 := book (X.extOrder19 X.paidGZD19 all)
def exteriorInbox19 := batch (X.exteriorBook19 all)

def bookedHard19 (i : X.HardExt19 all) : rest (X.extOrder19 X.paidGZD19 all) :=
  ⟨i.val,mem_filter.mpr ⟨mem_univ _,fun hx => (mem_sdiff.mp hx).2
    (X.hard_boundary19 all i.property (X.extLabel19 X.paidGZD19 all i.val)).1⟩⟩

def receivedHard19 (i : X.HardExt19 all) : scarce (X.exteriorBook19 all) :=
  ⟨X.bookedHard19 all i,mem_filter.mpr ⟨mem_univ _,
    (X.hard_boundary19 all i.property (X.extLabel19 X.paidGZD19 all i.val)).1⟩⟩

theorem booked_inj19 : Function.Injective (X.bookedHard19 all) :=
  fun _ _ h => Subtype.ext (congrArg (fun j : rest (X.extOrder19 X.paidGZD19 all) => j.val) h)

theorem hard_inj19 : Function.Injective (X.receivedHard19 all) :=
  fun _ _ h => X.booked_inj19 all (congrArg Subtype.val h)

theorem inbox_inj19 : Function.Injective fun i => (X.exteriorInbox19 all i).source :=
  fun _ _ he => Subtype.ext (Subtype.ext (Subtype.ext he))

def isolated19 := univ.filter fun i => X.receivedHard19 all i ∈ Y.soleExt19 (X.exteriorInbox19 all)

include h in
theorem isolated_count19 :
    (X.isolated19 all Y).card ≤ (univ.filter fun i => Y.rate i = .C4).card := by
  refine le_trans ?_ (Y.sole_count19 h (X.exteriorInbox19 all) (X.inbox_inj19 all))
  exact card_le_card_of_injOn (X.receivedHard19 all) (fun _ hi => (mem_filter.mp hi).2)
    (X.hard_inj19 all).injOn

theorem isolated_hard19 :
    (X.isolated19 all Y).card ≤ (X.extHard19 X.paidGZD19 all).card := by
  simpa using card_le_univ (X.isolated19 all Y)

theorem hard_rebate19 (i : X.HardExt19 all) :
    5/4 ≤ rebateAt Y (X.exteriorBook19 all) (X.bookedHard19 all i) +
      (if i ∈ X.isolated19 all Y then 5/4 else 0) := by
  by_cases hn : i ∈ X.isolated19 all Y
  · rw [ite_eq_left hn]
    exact le_add_of_nonneg_left (KRequest19.rebateAt_nonneg _ _ _)
  have hn' : X.receivedHard19 all i ∉ Y.soleExt19 (X.exteriorInbox19 all) :=
    fun hh => hn (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hx := Y.reduced_debit (X.exteriorInbox19 all) (X.receivedHard19 all i)
    (fun hc => le_of_not_gt (fun ht => hn' (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,ht⟩)))
  rw [ite_eq_right hn,add_zero]
  have hs : (X.exteriorBook19 all (X.bookedHard19 all i)).dest.val ∈ C.scarceSites :=
    (mem_filter.mp (X.receivedHard19 all i).property).2
  rw [rebateAt,dite_eq_left hs]
  change 5/4 ≤ 12 - Y.debit19 (X.exteriorInbox19 all) (X.receivedHard19 all i)
  linarith only [hx]

theorem rebates_lower19 :
    (5/4 : ℝ) * (X.extHard19 X.paidGZD19 all).card ≤
      rebate Y (X.exteriorBook19 all) + 5/4 * (X.isolated19 all Y).card := by
  have ha := sum_le_sum (s := univ) (fun i _ => X.hard_rebate19 all Y i)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,nsmul_eq_mul] at ha
  have hu := sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image (X.bookedHard19 all)))
    (fun j _ _ => KRequest19.rebateAt_nonneg Y (X.exteriorBook19 all) j)
  rw [sum_image (X.booked_inj19 all).injOn] at hu
  unfold rebate
  linarith only [ha,hu]

end
end Tuza.ColorPlan.RegularIndex


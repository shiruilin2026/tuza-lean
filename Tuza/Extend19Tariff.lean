import Tuza.Extend19Witness

/-! # Exact residual tariffs for hard exterior transfers

On any list of requests, including a merged list, only a C4
recipient can require more than 39/4. In a selected hard family
distinct sources force distinct red labels at every recipient.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)



open Tuza.Requests (routine)
namespace ScarceTable
variable {J : Type*} [Fintype J] (Y : C.ScarceTable) (A : J → C.Short19Request)

def costlyExt19 := univ.filter fun j => Y.rate (A j).dest = .C4
def soleExt19 := (Y.costlyExt19 A).filter fun j => (labels19 A (A j).dest).card < 2

theorem exterior_debit19 (j : J) :
    Y.debit19 A j ≤ 39/4 + (if j ∈ Y.costlyExt19 A then 1 else 0) +
      (if j ∈ Y.soleExt19 A then 5/4 else 0) := by
  simp only [debit19,tariff19,soleExt19,costlyExt19,mem_filter,mem_univ,true_and]
  cases Y.rate (A j).dest <;>
    norm_num [ScarceRate.shortPrice,ScarceRate.shortNeighbor,routine]
  split_ifs <;> norm_num
  omega

theorem exterior_tariff19 (e : J → Sym2 V) :
    (∑ j, (C.exteriorPrice19 (e j) + Y.debit19 A j)) ≤
      171/2 * Fintype.card J + (Y.costlyExt19 A).card + 5/4 * (Y.soleExt19 A).card := by
  have hh := sum_le_sum (s := univ) (fun j _ =>
    add_le_add (C.exterior_cap19 (e j)) (Y.exterior_debit19 A j))
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,filter_mem_eq_inter,
    univ_inter] at hh
  rw [sum_add_distrib]
  linarith only [hh]

include h in
theorem sole_unique19 (hs : Function.Injective fun j => (A j).source)
    {j : J} (hj : j ∈ Y.soleExt19 A) (i : J) (hd : (A i).dest = (A j).dest) : i = j := by
  have hx : (labels19 A (A j).dest).card ≤ 1 := Nat.le_of_lt_succ (mem_filter.mp hj).2
  have hm (k : J) (hk : (A k).dest = (A j).dest) : (A k).red ∈ labels19 A (A j).dest :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hk⟩)
  exact hs ((A i).same_contact h.feasible Y (A j) hd
    (card_le_one.mp hx _ (hm i hd) _ (hm j rfl))).2

include h in
theorem sole_count19 (hs : Function.Injective fun j => (A j).source) :
    (Y.soleExt19 A).card ≤ (univ.filter fun i => Y.rate i = .C4).card := by
  refine card_le_card_of_injOn (fun j => (A j).dest) ?_ ?_
  · exact fun _ hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hj).1).2⟩
  exact fun _ _ _ hj hd => Y.sole_unique19 h A hs hj _ hd

end ScarceTable

namespace RegularIndex
variable (X : C.RegularIndex) [Nonempty V] (all : Bool)

abbrev HardExt19 := ↥(X.extHard19 X.paidGZD19 all)

def hardOrder19 (i : X.HardExt19 all) : C.Short19Request :=
  let A := X.extLabel19 X.paidGZD19 all i.val
  ⟨i.val.val,⟨A.dest.val,(X.hard_boundary19 all i.property A).1⟩,A.f,A.p,A.k,A.joined⟩

theorem hard_source19 : Function.Injective fun i => (X.hardOrder19 all i).source :=
  fun _ _ he => Subtype.ext (Subtype.ext he)

theorem hard_price19 (i : X.HardExt19 all) :
    C.exteriorPrice19 (X.extLabel19 X.paidGZD19 all i.val).e = 303/4 := by
  have hx := (X.hard_boundary19 all i.property (X.extLabel19 X.paidGZD19 all i.val)).2
  norm_num [exteriorPrice19,rate,show 5 < _ from hx]

include h in
theorem hard_tariff19 (Y : C.ScarceTable) :
    (∑ i, (C.exteriorPrice19 (X.extLabel19 X.paidGZD19 all i.val).e +
      Y.debit19 (X.hardOrder19 all) i)) ≤
      171/2 * (X.extHard19 X.paidGZD19 all).card + (Y.costlyExt19 (X.hardOrder19 all)).card +
      5/4 * (univ.filter fun i => Y.rate i = .C4).card := by
  have hh := Y.exterior_tariff19 (X.hardOrder19 all) (fun i =>
    (X.extLabel19 X.paidGZD19 all i.val).e)
  rw [Fintype.card_coe] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Y.sole_count19 h (X.hardOrder19 all) (X.hard_source19 all))) (by norm_num)))

end RegularIndex
end
end Tuza.ColorPlan


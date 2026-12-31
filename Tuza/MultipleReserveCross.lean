import Tuza.MultipleReserve
import Tuza.DuoCrossCount
import Tuza.DispTotal

/-! # Every dispensable contact is based at a site with two paired sources -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}




def crossedReserve : SiteSet F := X.reserveSites ∩ X.crossedSites

def crossedCharge (a i : Fin (singleCount F)) : ℝ :=
  if i = a then 22 * (X.crossedReserve.card : ℝ) else 0

theorem crossed_reserve_sub : X.crossedReserve ⊆ X.reserveSites := inter_subset_left

theorem crossed_reserve_sites : X.crossedReserve ⊆ X.crossedSites := inter_subset_right

include h hi

theorem crossed_reserve_bound : X.crossedReserve.card ≤ 2 * C.release.card :=
  (card_le_card X.crossed_reserve_sites).trans (X.crossed_count h hi)

theorem crossed_of_disp (hd : C.Dispensable (X.entry i) T) : i ∈ X.crossedSites := by
  obtain ⟨_,P,κ,hP,_⟩ := hd
  obtain ⟨o,_,hc,f,r,d,H⟩ := (C.structured h hi).2 _ (X.entry_single i) P κ hP
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < _ from hc.symm ▸ Nat.one_lt_two)
  have base (j : X.entry i) (hj : j ≠ o) : C.BaseKey j.val (κ j) :=
    ⟨_,_,_,H.calls j hj,H.tag j,H.red j,H.eq j ▸ (hP.2 j).1⟩
  exact mem_filter.mpr ⟨mem_univ _,a.val,a.property,b.val,b.property,fun he => hne (Subtype.ext he),
    κ a,κ b,base a (mem_erase.mp ha).1,base b (mem_erase.mp hb).1,hP.1.ne hne⟩

theorem crossed_single (i : Fin (singleCount F)) :
    markBill (C := C) (X.dispSingle i) ≤ if i ∈ X.crossedSites then 22 else 0 := by
  split
  · exact X.disp_single h hi i
  rename_i hn
  have he : IsEmpty (X.dispEdges i) := by
    constructor
    intro a
    obtain ⟨_,_,_,_,hd⟩ := mem_filter.mp a.property
    exact hn (X.crossed_of_disp h hi hd)
  refine (MarkBuy.pack_bound (C := C) (fun a : X.dispEdges i => dispPay (C := C) a.val)).trans ?_
  simp

theorem crossed_cost (j i : Fin (singleCount F)) :
    (markBill (C := C) (X.dispBuy j i) : ℝ) ≤ X.crossedCharge j i := by
  by_cases he : i = j
  case neg => simp [dispBuy,crossedCharge,he,markBill]
  rw [dispBuy,crossedCharge,ite_eq_left he,ite_eq_left he]
  have hh : markBill (C := C) X.dispReserve ≤ 22 * X.crossedReserve.card := by
    refine (MarkBuy.pack_bound (C := C) (fun j : X.reserveSites => X.dispSingle j)).trans ?_
    refine (sum_le_sum (fun j _ => X.crossed_single h hi (j : X.reserveSites))).trans ?_
    change (∑ j ∈ X.reserveSites.attach, (if j.val ∈ X.crossedSites then (22:ℚ) else 0)) ≤ _
    rw [sum_attach _ (fun i => if i ∈ X.crossedSites then (22:ℚ) else 0),←sum_filter,
      sum_const,nsmul_eq_mul,filter_mem_eq_inter,mul_comm]
    exact le_rfl
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

end
end Tuza.ColorPlan.RegularIndex

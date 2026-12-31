import Tuza.AllocationBound

/-! # Sending one request at a specified regular contact (§§14–21) -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) {z : X.sites} (hf : IsFeasible (triangles G) F)

/-- The requesting end is S, the recipient is z. -/
def oneOrder (hf : IsFeasible (triangles G) F) (z : X.sites) (S : Edges V) (f : Sym2 V) (full : Bool) : X.Orders :=
  fun _ t e => if H : t = z ∧ ∃ r, C.CommonContact (X.single t) S e f r then
    let hw : C.SingleTests e {f} := Requests.of_contacts (S := X.single t) hf fun a ha =>
      (mem_singleton.mp ha).symm ▸ ⟨S,_,H.2.choose_spec⟩
    if full then ⟨{f},∅,hw,(Requests.none C e).headsTests⟩
    else ⟨∅,{f},(Requests.none C e).bothTests,hw⟩
  else Requests.none C e

variable (W : C.CommonContact (X.single z) S e f r) (full : Bool)
include W

theorem one_active (w : X.sites → Bool) {b : Bool} (hb : full = true ∨ b = true) :
    f ∈ (X.oneOrder hf z S f full w z e).active b := by
  rw [oneOrder,dite_eq_left ⟨rfl,r,W⟩]
  cases full <;> cases b <;> simp [Requests.active] at hb ⊢

include h hi

theorem one_fee (w : X.sites → Bool) (t : X.sites) :
    X.fees (X.oneOrder h.feasible z S f full) t w =
    if t = z then (if full then 9 else 4) * (if w z then 1 else 0) else 0 := by
  by_cases ht : t = z
  case neg => simp [fees,oneOrder,ht,Requests.none,Requests.fee]
  subst t
  cases hw : w z
  · simp [fees,hw]
  rw [fees,ite_eq_left hw]
  obtain ⟨_,R⟩ := (X.site z).exists_regular h hi
  have he : e ∈ X.demands z := mem_erase.mpr ⟨W.demand h.feasible R,W.left⟩
  rw [sum_eq_single_of_mem e he]
  · rw [oneOrder,dite_eq_left ⟨rfl,r,W⟩]
    cases full <;> norm_num [Requests.fee,hw]
  intro b _ hne
  have hn : ¬ ∃ t, C.CommonContact (X.single z) S b f t := by
    rintro ⟨t,B⟩
    exact hne (B.unique h R W).1
  simp [oneOrder,hn,Requests.none,Requests.fee]

theorem one_total :
    X.totalOrders P (X.oneOrder h.feasible z S f full) = (if full then 9 else 4) * P.p z := by
  have hh (t : X.sites) : X.avgIn P (X.oneOrder h.feasible z S f full) t =
      if t = z then (if full then 9 else 4) * P.p z else 0 := by
    simp only [avgIn,X.one_fee h hi W full]
    by_cases ht : t = z
    · cases full <;> simp only [ht,↓reduceIte,Bool.false_eq_true,Rat.cast_mul,Rat.cast_ofNat,
        apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
      all_goals
        rw [← P.marginal z,mul_sum]
        apply sum_congr rfl
        intro w _
        ring
    simp [ht]
  simp [totalOrders,hh]

end
end Tuza.ColorPlan.RegularIndex

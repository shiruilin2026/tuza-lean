import Tuza.Extend21Light

/-! # Elimination of the five-contact case and credit for all unselected examples -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (X : C.RegularIndex) (E : Finset (Edges V))

include h hi in
theorem reduced_cases21 (hu : i ∈ X.openClaims E) :
    C.ShortObstacle (X.entry i) ∨
    (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
    (∃ e f g k p d t, C.ThirdGrowth (X.entry i) e f g k ∧ C.SideBase (X.entry i) e g p d t ∧
      t ∉ extended G F ∧ C.fullTriangles g = {{g,p,t}}) ∨
    (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      (C.baseTriangles f).card ≤ 1 ∧ C.Primary f p k ∧
      (C.OrdinarySpoke p ∨ ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
       (U ∉ C.scarceSites ∨ ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
         C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f)) := by
  refine (X.reduce19 h hi (mem_filter.mp (X.openClaims_after E hu)).1).imp_right ?_
  refine fun H => H.resolve_left ?_
  rintro ⟨e,f,g,r,t,A,J,he⟩
  exact he.ne_empty (X.no_fifth21 h hi (mem_sdiff.mp hu).1 A J)

def fifthSites21 :=
  ((X.outsiders (X.totalAfter21 E) ∩ X.pending) \ X.discountSites).filter fun i =>
    ∃ e f g r t, C.TripleOne (X.entry i) e f g r t ∧ C.BaseKey f t ∧ (C.baseTriangles e).Nonempty

theorem fifth_sub21 : X.fifthSites21 E ⊆ X.outsiders (X.totalAfter21 E) :=
  fun _ hu => (mem_inter.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).1

variable [Nonempty V]

def fifthCharge21 (i : Fin (singleCount F)) :=
  X.reducedCharge i - if i ∈ X.fifthSites21 E then 5/4 else 0

theorem fifth_balance21 :
    X.balanceGap (X.totalAfter21 E) (X.fifthCharge21 E) =
      X.balanceGap (X.totalAfter21 E) X.reducedCharge - 5/4 * (X.fifthSites21 E).card := by
  have hs : (∑ i ∈ X.outsiders (X.totalAfter21 E), if i ∈ X.fifthSites21 E then (5/4:ℝ) else 0) =
      5/4 * (X.fifthSites21 E).card := by
    rw [sum_ite_mem,inter_eq_right.mpr (X.fifth_sub21 E),sum_const,nsmul_eq_mul,mul_comm]
  rw [balanceGap,balanceGap,← hs,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold fifthCharge21; ring

include h hi in
theorem fifth_prices21 (K : C.BlockKit) (P : X.Plans) (L : C.KLabels X.shortMembers)
    (hu : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule L) i (X.fifthCharge21 E i) := by
  by_cases hm : i ∈ X.fifthSites21 E
  case neg =>
    rw [fifthCharge21,ite_eq_right hm,sub_zero]
    exact X.reduced_prices h hi K P L hu
  obtain ⟨hx,e,f,g,r,t,A,J,hb⟩ := mem_filter.mp hm
  obtain ⟨hp,hd⟩ := mem_sdiff.mp hx
  have ha := X.fifth_affordable21 h hi A J hb
  have hn : i ∉ X.outstanding := fun hh => (mem_filter.mp (X.outstanding_local hh)).2 ha
  have hg := (mem_filter.mp (mem_inter.mp hp).2).2.2.2.le
  rw [fifthCharge21,ite_eq_left hm,reducedCharge,ite_eq_right hn,jointPrice,
    ite_eq_right hd,sub_zero,localClaimPrice,ite_eq_left ha,pagePrice]
  apply (X.fifth_local21 h hi K P _ _ A J hb).mono
  split <;> rw [min_eq_left hg] <;> norm_num

end
end Tuza.ColorPlan.RegularIndex

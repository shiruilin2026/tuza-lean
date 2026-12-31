import Tuza.Late21Joint

/-! # The actual late groups and the final split at the paired red

After the two-recipient clients have been served, form every remaining
G/Z group of size at least two. No priority order or cut bit is used in
the choice of members. Only singleton fibres remain for the other
short-transfer cases. -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

def lateSites21 := (X.residual21.image X.entry).filter fun S => ∃ e r, C.LatePair S e r

structure Labels21 (X : C.RegularIndex) where
  long : Edges V → Sym2 V
  red : Edges V → Sym2 V
  valid : ∀ S ∈ X.lateSites21, C.LatePair S (long S) (red S)

variable [Nonempty V]

def labels21 : X.Labels21 := by
  apply Classical.choice
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let _ : Nonempty (Sym2 V) := ⟨s(v,v)⟩
  choose! e r H using fun S (hs : S ∈ X.lateSites21) => (mem_filter.mp hs).2
  exact ⟨e,r,H⟩

def repeated21 := LatePair.repeatedSet X.labels21.red X.lateSites21

def remainder21 := X.after21 (X.gGroup21 ∪ X.repeated21)
def remainingDebt21 := X.debt21 (X.gGroup21 ∪ X.repeated21)

theorem mem_remainder21 :
    i ∈ X.remainder21 ↔ i ∈ X.residual21 ∧ X.entry i ∉ X.repeated21 := by
  simp only [remainder21,after21,residual21,mem_filter,mem_union]
  tauto

theorem repeated_sub21 : X.repeated21 ⊆ X.residual21.image X.entry :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem remaining_bounds :
    0 ≤ X.remainingDebt21 ∧ X.remainingDebt21 ≤ X.gap21 ∧
      X.remainingDebt21 ≤ 30 * X.remainder21.card := by
  have hh (i) (hi : i ∈ X.residual21) : 0 ≤ X.poolPrice X.paidSitesAll i - 86 :=
    sub_nonneg.mpr (mem_filter.mp
      (X.page_pending_sub (mem_sdiff.mp (X.mem_residual21.mp hi).1).1)).2.2.2.le
  have hs : X.remainder21 ⊆ X.residual21 := fun _ hi => (X.mem_remainder21.mp hi).1
  refine ⟨sum_nonneg fun i hi => hh i (hs hi),
    sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hh i hi),?_⟩
  have hm := sum_le_sum (s := X.remainder21) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [remainingDebt21,debt21,remainder21,mul_comm] using hm

include h in
theorem unpaired21 (hu : i ∈ X.remainder21) (A : C.LatePair (X.entry i) e r)
    (J : C.PriorityJoin (X.entry i) T f g k)
    (hf : f ≠ X.labels21.long (X.entry i)) (ht : T ∈ X.lateSites21) :
    g = X.labels21.long T := by
  obtain ⟨hi,hn⟩ := X.mem_remainder21.mp hu
  have hm : X.entry i ∈ X.lateSites21 :=
    mem_filter.mpr ⟨mem_image_of_mem _ hi,_,_,A⟩
  exact LatePair.short_target h _ _ X.labels21.valid (mem_sdiff.mpr ⟨hm,hn⟩) J hf ht

include h hi in
theorem full_solution21 (P : X.Plans) (K : C.BlockKit) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3 / 2 * X.fanMembers.card + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card +
        9/2 * X.gGroup21.card ≤
       86 * (singleCount F : ℝ) + (X.remainingDebt21 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  have ha := LatePair.pay_repeated h hi _ _ X.labels21.valid
  apply X.joint_solution21 h hi P K X.repeated_sub21 ha
  exact disjoint_left.mpr fun S hs => (X.labels21.valid S (mem_filter.mp hs).1).outside h

end RegularIndex
end
end Tuza.ColorPlan

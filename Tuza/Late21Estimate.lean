import Tuza.Late21Extend

/-! # Covering estimate after the two actual G requests to scarce sites

Both old short contacts and the late mixed-base contact are served by
one installation of the §20 policies. The charge at a G is at most
57.5 + 12 + 12 = 81.5, leaving 4.5 units of credit. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)}

def gSites21 := X.residual19.filter fun i => Nonempty (C.G21Site (X.entry i))
def gGroup21 := X.gSites21.image X.entry
def residual21 := X.after21 X.gGroup21
def gap21 := X.debt21 X.gGroup21

theorem gSub21 : X.gGroup21 ⊆ X.residual19.image X.entry :=
  image_mono _ (filter_subset _ _)

theorem cardG21 : X.gGroup21.card = X.gSites21.card :=
  card_image_of_injective _ X.entry.injective

def gChoice21 (i : X.gGroup21) : C.G21Site i.val := by
  apply Classical.choice
  obtain ⟨j,hj,hj'⟩ := mem_image.mp i.property
  rw [← hj']
  exact (mem_filter.mp hj).2

theorem mem_residual21 :
    i ∈ X.residual21 ↔ i ∈ X.residual19 ∧ ¬ Nonempty (C.G21Site (X.entry i)) := by
  simp only [residual21,after21,gGroup21,gSites21,mem_filter,mem_image,
    X.entry.injective.eq_iff,exists_eq_right]
  tauto

theorem gap21_bounds :
    0 ≤ X.gap21 ∧ X.gap21 ≤ X.gap19 ∧ X.gap21 ≤ 30 * X.residual21.card := by
  have hh (i) (hi : i ∈ X.residual19) : 0 ≤ X.poolPrice X.paidSitesAll i - 86 :=
    sub_nonneg.mpr (mem_filter.mp (X.page_pending_sub (mem_sdiff.mp hi).1)).2.2.2.le
  refine ⟨sum_nonneg fun i hi => hh i (mem_filter.mp hi).1,
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hh i hi),?_⟩
  have hm := sum_le_sum (s := X.residual21) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [gap21,debt21,residual21,mul_comm] using hm

include h hi P in
theorem solution21 [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3 / 2 * X.fanMembers.card + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card + 9/2 * X.gGroup21.card ≤
       86 * (singleCount F : ℝ) + (X.gap21 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨U,hu,hr⟩ := G21Site.submit h hi X.gChoice21
  let R (j : X.gGroup21 × Bool) := (X.gChoice21 j.1).request j.2
  refine X.extend21 h hi P K R hu (G21Site.disjoint h X.gChoice21) ?_ X.gSub21 ?_ ?_
  · intro T ht
    obtain ⟨i,b,hb⟩ := hr T ht
    exact ⟨(i,b),hb⟩
  · linarith only [Nat.cast_nonneg (α := ℝ) X.gGroup21.card]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat]
  linarith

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
include N hb hm hi hr

theorem selected_bonus21 :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card + 9/2 * X.gGroup21.card ≤
    392 * (packingNumber G : ℝ) + X.gap21 := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A, R, hA, hl, hw⟩ := X.solution21 N.optimal hi P K
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr, Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc, hw, hs]

theorem criterion21 (h :
    X.gap21 ≤ (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zGroup19.card + 21/2 * X.dGroup19.card + 9/2 * X.gGroup21.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.selected_bonus21 hb hm hi X hr]

end
end Tuza.NormalBlocks


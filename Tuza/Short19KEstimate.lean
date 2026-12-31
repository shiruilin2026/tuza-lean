import Tuza.Short19KSelection

/-! # Joint estimate with the savings at K

Every request addressed to K saves at least 22/3 from the uniform
allowance, even before counting repeated requests for the same site.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)}

def bookings19 (h : IsOptimal (triangles G) F) :=
  ColorPlan.KRequest19.books (X.dzOrders19 X.zChoiceK19 X.dChoiceK19 h)

include h hi

include P in
theorem solutionK19 [Nonempty V] :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)) ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3 / 2 * X.fanMembers.card + 4 * X.zGroupK19.card + 21/2 * X.dGroupK19.card +
        22/3 * (X.bookings19 h).card ≤
       86 * (singleCount F : ℝ) + (X.gapK19 + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨J⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨J.red, J.spoke, J.short, J.long, fun S hs => J.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨A, R, hA, hl, hp⟩ := X.page_solution_local h hi P K X.totalK19
    (X.selectedRule L) (q := X.pagePrice) X.subK19
    (X.combinedK19 h hi P K L X.zChoiceK19 X.dChoiceK19 X.separateK19 X.outsideK19)
    (fun i ho => X.other19 h hi P L ho) le_rfl (by norm_num)
  refine ⟨A, R, hA, hl, ?_⟩
  rw [X.totalCardK19,X.all_card,X.main_card] at hp
  simp only [Nat.cast_add] at hp
  unfold bookings19
  linarith only [hp,X.shortfallK19 h hi,
    ColorPlan.KRequest19.refund_lower (X.dzOrders19 X.zChoiceK19 X.dChoiceK19 h)]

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

theorem selected_bonusK19 :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zGroupK19.card + 21/2 * X.dGroupK19.card +
      22/3 * (X.bookings19 N.optimal).card ≤
    392 * (packingNumber G : ℝ) + X.gapK19 := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A, R, hA, hl, hw⟩ := X.solutionK19 N.optimal hi P K
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr, Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc, hw, hs]

theorem criterionK19 (h :
    X.gapK19 ≤ (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3 / 2 * X.fanMembers.card +
      36 * bonus G (B ∪ O) 21 11 + 4 * X.zGroupK19.card + 21/2 * X.dGroupK19.card +
      22/3 * (X.bookings19 N.optimal).card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,N.selected_bonusK19 hb hm hi X hr]

end
end Tuza.NormalBlocks

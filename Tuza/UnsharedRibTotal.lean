import Tuza.UnsharedRibSites

/-! # The total cost after synchronizing exterior grants to giants -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr

variable [Nonempty V]

theorem sweep_u_total (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ K P (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke),
      X.SweepJoint P K X.paidSitesAll (X.uSelected L M) (∑ i ∈ X.outsiders X.paidSitesAll, q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.paidSitesAll q := by
  obtain ⟨L⟩ := X.choose_K
  let L' : C.KLabels X.shortMembers :=
    ⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩
  obtain ⟨M⟩ := L'.group_exists
  have ht := N.sweep_estimate hb hm X hi hr X.paidSitesAll q (p := X.mainPrice) X.all_sub
    (fun K P R => X.u_net_all N.optimal hi P K R L' M) (fun K P => Hq K P L' M)
  unfold ColorPlan.RegularIndex.mainPrice at ht
  rw [X.all_card,X.main_card] at ht
  simp only [Nat.cast_add] at ht
  linarith only [ht]

end NormalBlocks
end
end Tuza




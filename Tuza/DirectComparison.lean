import Tuza.Direct22Final

/-! # The two rows of §12 and the local count of §23

Here A fixes one common choice of all auxiliary decisions before the cut.
The net omissions b and the saving F in the manuscript are A.netOmissions
and A.saving22. Both numerical inequalities hold for the same comparison.
-/
namespace Tuza.Manuscript
open Finset Components ColorPlan.RegularIndex.Direct22.Groups
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} {C : ColorPlan G (B ∪ O)}
    {K : C.BlockKit} {X : C.RegularIndex} {P : X.Plans}

/-- The two right sides in §12 bound actual bills. The counts on heads
are integer sums on small sets of bits, including at both constant strings. -/
structure Rows (O B : GroupFamily (Sym2 V)) {C : ColorPlan G (B ∪ O)}
    {K : C.BlockKit} {X : C.RegularIndex} {P : X.Plans} (A : X.Balanced K P)
    (D : PaidCover (triangles G))
    (U : Bool → Fin 1 → Signs.Cube (Fintype.card V) → PaidCover (triangles G)) : Prop where
  deterministic : D.bill ≤
    3 * ((B ∪ O).card : ℝ) - 2 * (books (B ∪ O)).card + (supplement G (B ∪ O)).card +
      6 * (deficit (triangles G) : ℝ) - A.netOmissions
  cut : (18/29) * meanBill (a := 0) (U true) + (11/29) * meanBill (a := 0) (U false) ≤
    3 * ((books (B ∪ O)).card : ℝ) + 3 * (singleCount (B ∪ O) : ℝ) / 2 + singleCount (B ∪ O) -
      (C.release.card : ℝ) / 2 - (11/29) * (inputless G O B).card - A.saving22
  target : 30 * (singleCount (B ∪ O) : ℝ) + (X.sites.card : ℝ)/4 ≤
    44 * A.netOmissions + 116 * A.saving22 + 14 * C.release.card
  localCount : ∀ i, PaidHeads (B ∪ O) 21 30 (U true i)
  constant : ∀ i b, 3 * (packingNumber G : ℝ) ≤ (U true i (fun _ => b)).bill

/-- Both rows and the target hold for every choice of admissible plans. -/
theorem rows (N : NormalBlocks G O B) (hn : 0 < packingNumber G)
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card) (hi : C.DistinctInputs)
    (K : C.BlockKit) (X : C.RegularIndex) (P : X.Plans) :
    ∃ A : X.Balanced K P, ∃ D U, Rows O B A D U := by
  obtain ⟨A,hl⟩ := Registry.build G hn O B N C hb hm hr hi K X P
  obtain ⟨D,hD⟩ := A.repair.cover N.optimal C.sub C.closes (N.optimal.residual_cases sdiff_subset)
  let U := N.reconfigured_bill hb hm X.moves hi A.rule A.buys
  refine ⟨A,D,U,?_,?_,A.overlap_target22,?_,?_⟩
  · rw [deficit_eq N.optimal]
    exact hD
  · have hc := N.weighted_reconfigured hb hm K X.moves hi A.rule A.buys
    rw [X.changed_count N.optimal] at hc
    unfold U ColorPlan.RegularIndex.Balanced.saving22 ColorPlan.RegularIndex.Balanced.furtherReleases
    linarith only [hc]
  · intro i
    have hh := N.reconfigured_local hb hm K hi X A.rule A.buys hl
    norm_num at hh
    exact hh
  intro i b
  have hs : occupied (B ∪ O) ⊆ (U true i (fun _ => b)).edges := by
    intro e he
    apply mem_union_left
    change e ∈ Cut.purchase G (extended G (B ∪ O)) _ _ _ (Cut.color (fun _ => b))
    refine (Cut.mem_purchase (N.optimal.feasible.occupied_edges he) _).mpr
      (.inr (.inl ⟨mem_union_left _ he,?_⟩))
    induction e using Sym2.ind with | h u v => simp [Cut.color]
  have ht : 3 * packingNumber G ≤ (U true i (fun _ => b)).edges.card :=
    (Nat.le_add_right _ _).trans (N.optimal.support_size.trans (card_le_card hs))
  exact le_trans (by exact_mod_cast ht) (U true i (fun _ => b)).pays

/-- Multiply the deterministic row by 44, the cut row by 116, and
retain the supplement and regular-site surpluses in the sum. -/
theorem Rows.combine (N : NormalBlocks G O B) {A : X.Balanced K P} {D U}
    (H : Rows O B A D U) :
    LocalBills23 G (B ∪ O) 21 30 (NormalBlocks.retained22 O B X) := by
  refine ⟨D,U,H.localCount,H.constant,?_⟩
  have hp : (B ∪ O).card ≤ packingNumber G := N.optimal.feasible.card_le_nu (triangles_triple G)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  simp only [Nat.cast_add] at he hs
  have hd := H.deterministic
  rw [deficit_eq N.optimal] at hd ⊢
  unfold NormalBlocks.retained22
  unfold packingNumber at *
  linarith only [hd,H.cut,H.target,he,hs]

end
end Tuza.Manuscript

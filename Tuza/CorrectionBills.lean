import Tuza.PaperBills

/-! # A direct construction of the bills from the correction budget -/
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



omit hr in
theorem correction_bills (A : C.Corrections K) (Y : Repairs G (B ∪ O))
    (H : A.Buys X.moveReds)
    (hl : Cut.IntegerBill 21 (5 * packingNumber G) (fun x => A.count true (Cut.color x)))
    {z : ℝ} (hw : A.weight - 36 * C.specialSingles.card - 36 * X.moveSites.card ≤
      86 * (singleCount (B ∪ O) : ℝ) + 14 * C.release.card +
      44 * ((Y.omitEdges.card : ℝ) - Y.buy.card) + z)
    (hd : (supplement G (B ∪ O)).card ≤ C.release.card + (inputless G O B).card) :
    PaperBills G (B ∪ O) z := by
  obtain ⟨R,hR,hsize⟩ := (triangles_triple G).exists_cover
  let D : PaidCover (triangles G) :=
    ⟨R,hR,(coveringNumber G : ℝ),Nat.cast_le.mpr hsize.le⟩
  let U := N.reconfigured_bill hb hm X.moves hi A H
  refine ⟨D,U,?_,?_,?_⟩
  · intro i
    have hh := N.reconfigured_local hb hm K hi X A H hl
    norm_num at hh
    exact hh
  · intro i b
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
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have ha := (Nat.cast_le (α := ℝ)).mpr (Y.six N.optimal)
  have hf := (Nat.cast_le (α := ℝ)).mpr hd
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ha hf he hs
  have hcut := N.weighted_reconfigured hb hm K X.moves hi A H
  rw [X.changed_count N.optimal] at hcut
  rw [deficit_eq N.optimal]
  change 44 * (coveringNumber G : ℝ) + _ + _ +
    128 * ((packingNumber G - (B ∪ O).card : ℕ) : ℝ) ≤ _
  unfold U
  linarith only [ha,hf,he,hs,hcut,hw]

end NormalBlocks
end
end Tuza

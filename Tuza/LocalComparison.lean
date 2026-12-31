import Tuza.BeforeComparison
import Tuza.LocalSingles

/-! # The locality and mean estimates for concrete purchases -/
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

variable (hi : C.DistinctInputs) (X : C.RegularIndex)
    (A : C.Corrections K) (H : A.Buys X.moveReds) {d : ℕ} {L : ℝ}
include hm hi H

theorem reconfigured_local
    (hl : Cut.IntegerBill d (L * packingNumber G) (fun x => A.count true (Cut.color x))) :
    PaidHeads (B ∪ O) (max 2 d) (6 + L)
      (N.reconfigured_bill hb hm X.moves hi A H true 0) := by
  constructor
  · have hh := (N.heads_integer hb K (X.moves.all_sub N.optimal hi) A.pairs).add hl
    rw [← add_mul] at hh
    exact hh
  intro x e he hx
  have hp : e ∈ K.initial (C.reconfigured X.changedBases) true A.pairs (Cut.color x) :=
    Cut.positive_edge (N.optimal.feasible.occupied_edges he) (mem_union_left _ he) hx
  exact mem_union_left _ hp

theorem moved_bonus (Y : Repairs G (B ∪ O))
    (hl : Cut.IntegerBill d (L * packingNumber G) (fun x => A.count true (Cut.color x))) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      58 * C.release.card + 44 * (inputless G O B).card + 36 * C.specialSingles.card +
      36 * X.moveSites.card + 44 * ((Y.omitEdges.card : ℝ) - Y.buy.card) +
      36 * bonus G (B ∪ O) (max 2 d) (6 + L) ≤
    392 * (packingNumber G : ℝ) + 44 * (supplement G (B ∪ O)).card +
      A.weight - 86 * singleCount (B ∪ O) := by
  have hd := (Nat.cast_le (α := ℝ)).mpr (Y.six N.optimal)
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hp)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (singleCount_add (B ∪ O))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hd he hs
  have hh : (coveringNumber G : ℝ) + bonus G (B ∪ O) (max 2 d) (6 + L) / 2 ≤
      meanBill (a := 0) (N.reconfigured_bill hb hm X.moves hi A H true) := by
    refine le_expect univ_nonempty ?_
    intro i _
    exact (N.reconfigured_local hb hm K hi X A H hl).gain N.optimal
  have ht : (coveringNumber G : ℝ) ≤
      meanBill (a := 0) (N.reconfigured_bill hb hm X.moves hi A H false) := meanBill_lower _
  have hw := N.weighted_reconfigured hb hm K X.moves hi A H
  rw [X.changed_count N.optimal] at hw
  rw [deficit_eq N.optimal]
  change 160 * (coveringNumber G : ℝ) + 128 * ((packingNumber G - (B ∪ O).card : ℕ) : ℝ)
    + _ + _ + _ + _ + _ + _ ≤ _
  linarith only [hd,he,hs,hh,ht,hw]

omit H in
theorem routed_bonus (hr : C.release.card = (supplement G O).card) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      36 * bonus G (B ∪ O) 21 11 ≤
    392 * (packingNumber G : ℝ) + X.routeGap := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hl,hw⟩ := X.route_solution_local N.optimal hi K P
  have hc := N.moved_bonus hb hm K hi X A hA R hl
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  norm_num at hc
  linarith only [hc,hw,hs]

end NormalBlocks
end
end Tuza

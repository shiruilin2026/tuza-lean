import Tuza.ReconfiguredBill

/-! # The reconfigured settlement and the two refinements (§§22–23)

The only incidence work needed here is coverage of contacts. The
inputless-block allowance, the distinction between original and special
releases, and the two cuts are accounted for explicitly.
-/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E : Edges V} {c : V → Bool}

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (hr : C.release.card = (supplement G O).card)
    (hi : C.DistinctInputs) (X : C.RegularIndex) (D : X.Plans) (A : X.Balanced K D)
include hm hr hi

def payment_comparison (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card)
    (hi : C.DistinctInputs) (X : C.RegularIndex) (D : X.Plans)
    {K : C.BlockKit} (A : X.Balanced K D) : Comparison (triangles G) (B ∪ O) := by
  have det := A.repair.cover N.optimal C.sub C.closes (N.optimal.residual_cases sdiff_subset)
  refine ⟨N.optimal,(supplement G (B ∪ O)).card,C.release.card,(inputless G O B).card,
    by rw [hr]; exact N.supplement_bound,X.netLedger D,det.choose,
    det.choose_spec.trans (sub_le_sub_left A.saving _),0,Fintype.card V,
    N.reconfigured_bill hb hm X.moves hi A.rule A.buys true,
    N.reconfigured_bill hb hm X.moves hi A.rule A.buys false,?_⟩
  have hw := N.weighted_reconfigured hb hm K X.moves hi A.rule A.buys
  rw [X.changed_count N.optimal] at hw
  linarith only [hw,A.balance]

include A in
theorem payment_deficit :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  rw [deficit_eq N.optimal]
  exact (N.payment_comparison hb hm hr hi X D A).deficit (triangles_triple G)

variable {D₀ : ℕ} {L : ℝ}
theorem payment_sparse
    (h : Cut.IntegerBill D₀ (L * packingNumber G) (fun x => A.rule.count true (Cut.color x))) :
    (N.payment_comparison hb hm hr hi X D A).Sparse (max 2 D₀) (6 + L) := by
  constructor
  · intro i
    have hh := (N.heads_integer hb K (X.moves.all_sub N.optimal hi) A.rule.pairs).add h
    rw [← add_mul] at hh
    exact hh
  · refine ⟨(Fintype.equivFin V).toEmbedding,?_⟩
    intro i x e he hx
    have hi : e ∈ K.initial (C.reconfigured X.changedBases) true A.rule.pairs (Cut.color x) :=
      Cut.positive_edge (N.optimal.feasible.occupied_edges he) (mem_union_left _ he) hx
    exact mem_union_left _ hi

theorem payment_combined
    (h : Cut.IntegerBill D₀ (L * packingNumber G) (fun x => A.rule.count true (Cut.color x))) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      (11 / 2 * ((C.release.card : ℝ) + (inputless G O B).card -
        (supplement G (B ∪ O)).card) + (X.sites.card : ℝ) / 32) +
      max (9 * eta (max 2 D₀) * Real.sqrt (packingNumber G))
        (spreadConstant (max 2 D₀) (6 + L) * supportRadius G (B ∪ O)) ≤
      49 * (packingNumber G : ℝ) := by
  rw [deficit_eq N.optimal]
  exact (N.payment_sparse hb hm K hr hi X D A h).combined

end NormalBlocks
end
end Tuza

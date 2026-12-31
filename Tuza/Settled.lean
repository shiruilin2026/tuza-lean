import Tuza.ContactBill

/-! # The weighted comparison with graph-defined block and contact payments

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

namespace ColorPlan

structure Settled (C : ColorPlan G F) (K : C.BlockKit) where
  special : GroupFamily (Sym2 V)
  selected : C.SpecialBooks special
  repair : Repairs G F
  ledger : Ledger (singleCount F) C.release.card
  saving : (∑ i, ledger.saving i) ≤ (repair.omitEdges.card : ℝ) - repair.buy.card
  rule : Corrections K
  budget : rule.weight - 36 * special.card ≤ (∑ i, ledger.cost i) + ∑ r, ledger.joint r

end ColorPlan

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (hr : C.release.card = (supplement G O).card) (P : C.Settled K)
include hm hr

def settlement (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card)
    {K : C.BlockKit} (P : C.Settled K) : Comparison (triangles G) (B ∪ O) := by
  have det := P.repair.cover N.optimal C.sub C.closes (N.optimal.residual_cases sdiff_subset)
  refine ⟨N.optimal,(supplement G (B ∪ O)).card,C.release.card,(inputless G O B).card,
    by rw [hr]; exact N.supplement_bound,P.ledger,det.choose,
    det.choose_spec.trans (sub_le_sub_left P.saving _),0,Fintype.card V,
    N.correction_bill hb hm P.selected P.rule true,
    N.correction_bill hb hm P.selected P.rule false,?_⟩
  linarith only [N.weighted_correction hb hm K P.selected P.rule,P.budget]

include P in
theorem settled_deficit :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  rw [deficit_eq N.optimal]
  exact (N.settlement hb hm hr P).deficit (triangles_triple G)

omit hm hr in
theorem heads_integer (he : E ⊆ C.compulsory) (σ : C.B → Fin 3) :
    Cut.IntegerBill 2 (6 * packingNumber G) (fun x =>
      ((K.initial E true σ (Cut.color x)).card : ℝ)) := by
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  have hc : (extended G (B ∪ O)).card + (C.compulsory \ E).card +
      (∅ : Edges V).card + (∅ : Edges V).card ≤ 6 * packingNumber G := by
    have := N.heads_count hb he
    have := singleCount_add (B ∪ O)
    rw [card_empty]
    omega
  exact Cut.cost_integer (by exact_mod_cast hc) G

/-- No new hypothesis about the initial purchases or the support
is needed for the two additional savings of §23. -/
theorem settlement_sparse {D : ℕ} {L : ℝ}
    (h : Cut.IntegerBill D (L * packingNumber G) (fun x => P.rule.count true (Cut.color x))) :
    (N.settlement hb hm hr P).Sparse (max 2 D) (6 + L) := by
  constructor
  · intro i
    have hh := (N.heads_integer hb K (P.selected.compulsory N.optimal.feasible) P.rule.pairs).add h
    rw [← add_mul] at hh
    exact hh
  · refine ⟨(Fintype.equivFin V).toEmbedding,?_⟩
    intro i x e he hx
    have hi : e ∈ K.initial (bases P.special) true P.rule.pairs (Cut.color x) :=
      Cut.positive_edge (N.optimal.feasible.occupied_edges he) (mem_union_left _ he) hx
    exact mem_union_left _ hi

theorem settled_combined {D : ℕ} {L : ℝ}
    (h : Cut.IntegerBill D (L * packingNumber G) (fun x => P.rule.count true (Cut.color x))) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      (11 / 2 * ((C.release.card : ℝ) + (inputless G O B).card -
        (supplement G (B ∪ O)).card) + (P.ledger.regular.card : ℝ) / 32) +
      max (9 * eta (max 2 D) * Real.sqrt (packingNumber G))
        (spreadConstant (max 2 D) (6 + L) * supportRadius G (B ∪ O)) ≤
      49 * (packingNumber G : ℝ) := by
  rw [deficit_eq N.optimal]
  exact (N.settlement_sparse hb hm K hr P h).combined

end NormalBlocks
end
end Tuza

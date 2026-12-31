import Tuza.Funding
import Tuza.Spread

/-! # Local bills after normalization (§23)

The initial cut uses at most six terms per unit of packing number.
It remains to control the terms for the changes to this cut. -/

namespace Tuza
open Finset Sym2 Signs
noncomputable section

theorem Cut.IntegerBill.add {m d e : ℕ} {b c : ℝ} {f g : Cube m → ℝ}
    (hf : Cut.IntegerBill d b f) (hg : Cut.IntegerBill e c g) :
    Cut.IntegerBill (max d e) (b + c) (fun x => f x + g x) := by
  obtain ⟨k,s,u,hk,hs,hu,hf⟩ := hf
  obtain ⟨l,t,v,hl,ht,hv,hg⟩ := hg
  refine ⟨k+l, Fin.append s t, Fin.append u v, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_add]
    exact add_le_add hk hl
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (hs i).trans (le_max_left _ _)
    | right i => rw [Fin.append_right]; exact (ht i).trans (le_max_right _ _)
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]; exact hu i
    | right i => rw [Fin.append_right,Fin.append_right]; exact hv i
  · intro x
    dsimp only
    rw [Fin.sum_univ_add,hf,hg]
    simp only [Fin.append_left,Fin.append_right]

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {D : ℕ} {L : ℝ}

namespace Program

variable (P : Program G F)

theorem initial_local :
    Cut.IntegerBill 2 (6 * packingNumber G) (fun x =>
      ((initialCut G F P.blocks P.released x).card : ℝ)) := by
  have hs : (books F).card ≤ F.card := card_le_card (filter_subset _ _)
  have hp : F.card ≤ packingNumber G := P.optimal.feasible.card_le_nu (triangles_triple G)
  have hi : (extended G F).card + (bases (F \ P.blocks) \ P.released).card +
      (∅ : Finset (Sym2 V)).card + (∅ : Finset (Sym2 V)).card ≤ 6 * packingNumber G := by
    have := card_sdiff_add_card_eq_card P.released_sub
    have := P.initial
    rw [card_empty]
    omega
  exact Cut.cost_integer (by exact_mod_cast hi) G

/-- The additional local checks required of the policy for heads. In
particular we only need to describe its corrections, and we can allow
any number of cancellations consistent with the stated count. -/
structure LocalChanges (D : ℕ) (L : ℝ) : Prop where
  terms : ∀ i, Cut.IntegerBill D (L * packingNumber G) (fun x => (P.head i x).net)
  kept : ∀ i x, ∀ e ∈ occupied F, (∀ v ∈ e, Cut.color x v = true) →
    e ∉ (P.head i x).dropEdges ∨ e ∈ (P.head i x).addEdges

variable {P}

theorem LocalChanges.sparse (h : P.LocalChanges D L) :
    P.full.Sparse (max 2 D) (6 + L) := by
  constructor
  · intro i
    have hb := P.initial_local.add (h.terms i)
    rw [← add_mul] at hb
    exact hb
  · refine ⟨(Fintype.equivFin V).toEmbedding,?_⟩
    intro i x e he hx
    rcases h.kept i x e he hx with hd | ha
    · have hi : e ∈ initialCut G F P.blocks P.released x :=
        Cut.positive_edge (P.optimal.feasible.occupied_edges he) (mem_union_left _ he) hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hd⟩)
    · exact mem_union_right _ ha

theorem LocalChanges.combined (h : P.LocalChanges D L) :
    20 * (coveringNumber G : ℝ) + 16 * ((packingNumber G - F.card : ℕ) : ℝ) +
      (11 / 2 * ((P.released.card : ℝ) + P.k - (supplement G F).card) +
        (P.ledger.regular.card : ℝ) / 32) +
      max (9 * eta (max 2 D) * Real.sqrt (packingNumber G))
        (spreadConstant (max 2 D) (6 + L) * supportRadius G F) ≤
      49 * (packingNumber G : ℝ) :=
  h.sparse.combined

end Program
end
end Tuza

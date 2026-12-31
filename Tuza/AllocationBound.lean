import Tuza.ItemAssembly

/-! # From an allocation on actual sites to all three bounds (§§22–23) -/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {B O : GroupFamily (Sym2 V)}
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (hr : C.release.card = (supplement G O).card)
    (hi : C.DistinctInputs) (X : C.RegularIndex) (D : X.Plans)
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (A : X.Allocation K D Ω ι)
include hm hr hi A

theorem allocation_deficit :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  obtain ⟨L⟩ := A.realize N.optimal hi
  exact N.payment_deficit hb hm K hr hi X D L

theorem allocation_sparse {d : ℕ} {B₀ : ι → ℝ} {L : ℝ}
    (H : ∀ ω i, X.LocalAmount (A.charges ω i) d (B₀ i))
    (bound : ∑ i, B₀ i ≤ L * packingNumber G) :
    ∃ J : X.Balanced K D, (N.payment_comparison hb hm hr hi X D J).Sparse
      (max 2 (max 17 d)) (6 + (2 + L)) := by
  obtain ⟨J,hJ⟩ := A.realize_local N.optimal hi H
  refine ⟨J,N.payment_sparse hb hm K hr hi X D J (hJ.relax le_rfl ?_)⟩
  rw [add_mul]
  exact add_le_add le_rfl bound

theorem allocation_combined {d : ℕ} {B₀ : ι → ℝ} {L : ℝ}
    (H : ∀ ω i, X.LocalAmount (A.charges ω i) d (B₀ i))
    (bound : ∑ i, B₀ i ≤ L * packingNumber G) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      (11 / 2 * ((C.release.card : ℝ) + (inputless G O B).card -
        (supplement G (B ∪ O)).card) + (X.sites.card : ℝ) / 32) +
      max (9 * eta (max 17 d) * Real.sqrt (packingNumber G))
        (spreadConstant (max 17 d) (8 + L) * supportRadius G (B ∪ O)) ≤
      49 * (packingNumber G : ℝ) := by
  obtain ⟨J,hJ⟩ := N.allocation_sparse hb hm K hr hi X D A H bound
  rw [show max 2 (max 17 d) = max 17 d by omega,show 6 + (2 + L) = 8 + L by ring] at hJ
  rw [deficit_eq N.optimal]
  exact hJ.combined

end NormalBlocks
end
end Tuza

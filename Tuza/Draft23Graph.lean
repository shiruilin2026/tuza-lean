import Tuza.Draft23Results

/-! # §23. Passing from the local purchases to a graph

The only construction assumed here is the remaining purchase rule
from §§14–22. The normalization, input assignment, block choices and
regular enabling plans are constructed before using that rule.
The triangle-free case needs no such construction.
-/
namespace Tuza
open Finset Components Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B F : GroupFamily (Sym2 V)} {d : ℕ} {L z : ℝ}

theorem DraftResults.zero (h : IsOptimal (triangles G) F) (hz : packingNumber G = 0)
    (d : ℕ) (L : ℝ) : DraftResults G F d L 0 := by
  have hF : F = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (h.feasible.card_le_nu (triangles_triple G) |>.trans hz.le))
  have he : IsCover (triangles G) ∅ := by
    intro T ht
    have hp : IsPacking (triangles G) {T} := by simp [IsPacking,ht]
    have hn : 1 ≤ packingNumber G := by simpa [packingNumber] using hp.card_le
    omega
  have hd : deficit (triangles G) = 0 := by
    rw [deficit_eq h,show nu (triangles G) = 0 from hz]
    exact Nat.zero_sub _
  let Z : PaidCover (triangles G) := ⟨∅,he,0,by simp⟩
  refine ⟨h,⟨Z,fun _ _ _ => Z,?_,?_,?_⟩,le_rfl⟩
  · intro i
    constructor
    · refine ⟨0,Fin.elim0,Fin.elim0,by simp [hz],fun j => Fin.elim0 j,
        fun j => Fin.elim0 j,?_⟩
      simp [Z]
    simp [hF,occupied]
  · simp [Z,hz]
  simp [Z,meanBill,hz,hd]

/-- Hypothesis on the single remaining cost calculation. The bounds
d and L are fixed before the graph and the choice of its normalization. -/
def Draft23Build (G : SimpleGraph V) (d : ℕ) (L : ℝ) : Prop :=
  ∀ O B, NormalBlocks G O B → ∀ C : ColorPlan G (B ∪ O), C.B = B →
    C.marks = B.biUnion (blockSet G) \ supplement G O →
    C.release.card = (supplement G O).card → C.DistinctInputs →
    ∀ (K : C.BlockKit) (X : C.RegularIndex) (P : X.Plans),
    ∃ A : X.Balanced K P,
      Cut.IntegerBill d (L * packingNumber G) (fun x => A.rule.count true (Cut.color x))

namespace Draft23Build

theorem positive (H : Draft23Build G d L) (hn : 0 < packingNumber G) :
    ∃ O B, NormalBlocks G O B ∧
      ∃ (C : ColorPlan G (B ∪ O)) (X : C.RegularIndex),
      C.B = B ∧ C.marks = B.biUnion (blockSet G) \ supplement G O ∧
      C.release.card = (supplement G O).card ∧ C.DistinctInputs ∧
      DraftResults G (B ∪ O) (max 2 d) (6+L) (NormalBlocks.retained22 O B X) := by
  have hV : Nonempty V := by
    have ht : (triangles G).Nonempty := by
      by_contra hh
      have hem : IsCover (triangles G) ∅ := fun T h => False.elim (hh ⟨T,h⟩)
      have hc : coveringNumber G ≤ 0 := hem.tau_le
      exact hn.not_ge ((elementary_bounds G).1.trans hc)
    obtain ⟨t,ht⟩ := ht
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    exact ⟨v⟩
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := hF.normalized hV
  obtain ⟨S⟩ := N.sources
  obtain ⟨C,hb,hm,hs⟩ := N.coloring_for S hV
  have hr := (congrArg card hs).trans (card_image_of_injOn S.inj)
  have hi := C.distinct_of_sources N.optimal.feasible S hs
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  exact ⟨O,B,N,C,X,hb,hm,hr,hi,N.draft23 hb hm hr hi K X P (H O B N C hb hm hr hi K X P)⟩

theorem results (H : 0 < packingNumber G → Draft23Build G d L) :
    ∃ F z, DraftResults G F (max 2 d) (6+L) z := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨O,B,_,C,X,_,_,_,_,h⟩ := positive (H hn) hn
    exact ⟨_,_,h⟩
  obtain ⟨F,hF⟩ := exists_optimal (triangles G)
  exact ⟨_,_,DraftResults.zero hF (by omega) _ _⟩

end Draft23Build
end
end Tuza

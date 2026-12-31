import Tuza.FourComparison
import Tuza.FlexCases

/-! # A 170127/68600 bound with the deficit -/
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
include X in
theorem weighted_deficit_170127 :
    68600 * coveringNumber G + 56937 * deficit (triangles G) ≤ 170127 * packingNumber G := by
  have H := N.four_comparison hb hm X hi hr (α := 187/1715) (β := 43/100)
    (γ := 1/21) (z := 8228/1715) (y := 3)
    (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu => X.flex_cases N.optimal hi hu)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H]

end NormalBlocks

theorem bound170127_deficit (G : SimpleGraph V) :
    68600 * coveringNumber G + 56937 * deficit (triangles G) ≤ 170127 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.weighted_deficit_170127 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound170127 (G : SimpleGraph V) :
    68600 * coveringNumber G ≤ 170127 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound170127_deficit G)

/-- The coefficient is strictly smaller than 62/25 for every positive packing. -/
theorem below_sixty_two (G : SimpleGraph V) (hp : 0 < packingNumber G) :
    25 * coveringNumber G < 62 * packingNumber G := by
  have := bound170127 G
  omega

end
end Tuza


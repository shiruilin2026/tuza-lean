import Tuza.RebateComparison
import Tuza.RebateCases

/-! # A 3022915/1219480 bound with the deficit -/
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
theorem weighted_deficit_3022915 :
    1219480 * coveringNumber G + 1010773 * deficit (triangles G) ≤ 3022915 * packingNumber G := by
  have H := N.rebate_comparison hb hm X hi hr (α := 3199/30487) (β := 12552/30487)
    (γ := 1773/30487) (z := 140756/30487) (y := 87566/30487) (δ := 1/8)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu => X.rebate_cases N.optimal hi hu)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H]

end NormalBlocks

theorem bound3022915_deficit (G : SimpleGraph V) :
    1219480 * coveringNumber G + 1010773 * deficit (triangles G) ≤ 3022915 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.weighted_deficit_3022915 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound3022915 (G : SimpleGraph V) :
    1219480 * coveringNumber G ≤ 3022915 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound3022915_deficit G)

theorem below_2479 (G : SimpleGraph V) (hp : 0 < packingNumber G) :
    1000 * coveringNumber G < 2479 * packingNumber G := by
  have := bound3022915 G
  omega

end
end Tuza



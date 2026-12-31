import Tuza.FourComparison
import Tuza.FourStrongCases

/-! # A 67367/27160 bound with the deficit -/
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
theorem weighted_deficit_67367 :
    27160 * coveringNumber G + 22553 * deficit (triangles G) ≤ 67367 * packingNumber G := by
  have H := N.four_comparison hb hm X hi hr (α := 75/679) (β := 2665/6111)
    (γ := 1/25) (z := 3300/679) (y := 17/5)
    (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro i hu hn hd
      obtain ⟨a,b,d,c,hw,hq⟩ := X.four_strong_cases N.optimal hi hu hn hd
      exact ⟨a,b,d,c,hw,X.flex_of_prime hq⟩)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H]

end NormalBlocks

theorem bound67367_deficit (G : SimpleGraph V) :
    27160 * coveringNumber G + 22553 * deficit (triangles G) ≤ 67367 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.weighted_deficit_67367 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound67367 (G : SimpleGraph V) :
    27160 * coveringNumber G ≤ 67367 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound67367_deficit G)

end
end Tuza

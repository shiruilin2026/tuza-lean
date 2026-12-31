import Tuza.SupplyComparison

/-! # A 2417/967 bound with the deficit -/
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
theorem weighted_deficit_2417 :
    967 * coveringNumber G + 965 * deficit (triangles G) ≤ 2417 * packingNumber G := by
  have H := N.supply_comparison hb hm X hi hr (α := 3/22) (β := 23/50) (z := 87/11) (y := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hu => X.supply_cases N.optimal hi hu)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H]

end NormalBlocks

theorem bound2417_deficit (G : SimpleGraph V) :
    967 * coveringNumber G + 965 * deficit (triangles G) ≤ 2417 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.weighted_deficit_2417 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound2417 (G : SimpleGraph V) :
    967 * coveringNumber G ≤ 2417 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound2417_deficit G)

theorem five_halves (G : SimpleGraph V) :
    2 * coveringNumber G + deficit (triangles G) ≤ 5 * packingNumber G := by
  have h := bound2417_deficit G
  omega

end
end Tuza








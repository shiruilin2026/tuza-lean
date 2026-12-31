import Tuza.BaseCombined

/-! # A simultaneous estimate from covering the released bases -/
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
open ColorPlan.RegularIndex

include X in
theorem combined_deficit_32149 :
    12777 * coveringNumber G + 13603 * deficit (triangles G) ≤ 32149 * packingNumber G := by
  have H := N.release_comparison hb hm X hi hr X.ordinaryDebit X.prepaidDebit
    (fun K P L _ hu => X.user_direct N.optimal hi K P L hu)
    (fun K P L _ hu => X.user_released N.optimal hi K P _ _ hu)
    (α := 53/281) (μ := 1/3) (z := 3074/281)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro i _
      by_cases hm : X.manyBases i
      · norm_num [ordinaryDebit,prepaidDebit,hm]
      by_cases hu : i ∈ X.baseUsers <;> norm_num [ordinaryDebit,prepaidDebit,hm,hu])
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H]

end NormalBlocks

theorem bound32149_deficit (G : SimpleGraph V) :
    12777 * coveringNumber G + 13603 * deficit (triangles G) ≤ 32149 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.combined_deficit_32149 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound32149 (G : SimpleGraph V) :
    12777 * coveringNumber G ≤ 32149 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound32149_deficit G)

end
end Tuza





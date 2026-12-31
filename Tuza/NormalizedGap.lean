import Tuza.RebateLimits

/-! # A 49/20 criterion for a normalized family, with integer rounding -/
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
theorem singles_release_bound :
    1219480 * coveringNumber G + 975584 * deficit (triangles G) ≤
      2987726 * packingNumber G + 35189 * (singleCount (B ∪ O) + (supplement G O).card) := by
  have H := N.rebate_gap hb hm X hi hr (α := 3199/30487) (β := 12552/30487)
    (γ := 1773/30487) (z := 140756/30487) (y := 87566/30487) (δ := 1/8)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu => X.rebate_cases N.optimal hi hu)
  have hc := congrArg (Nat.cast : ℕ → ℝ) (X.reserve_count N.optimal hi)
  rw [Nat.cast_add] at hc
  rw [hr,hc] at H
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H,Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

omit hb hm hi hr in
theorem normalized_gap :
    1219480 * coveringNumber G + 975584 * deficit (triangles G) ≤
      2987726 * packingNumber G + 35189 * (singleCount (B ∪ O) + (supplement G O).card) := by
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y inferInstance
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  exact N.singles_release_bound hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
    ((congrArg card hr).trans (card_image_of_injOn Y.inj))

omit hb hm hi hr in
theorem normalized_bound49 (hc : 35189 * (singleCount (B ∪ O) + (supplement G O).card)
    ≤ 975584 * deficit (triangles G) + 60973) : Bound49 G := by
  have := N.normalized_gap
  unfold Bound49
  omega

end NormalBlocks

theorem deficit_bound49 (G : SimpleGraph V)
    (hc : 35189 * packingNumber G ≤ 1010773 * deficit (triangles G) + 60973) :
    Bound49 G := by
  have := bound3022915_deficit G
  unfold Bound49
  omega

theorem Critical49.deficit_restriction (h : Critical49 G) :
    1010773 * deficit (triangles G) + 60974 ≤ 35189 * packingNumber G := by
  have := bound3022915_deficit G
  have := h.bad
  omega

end
end Tuza

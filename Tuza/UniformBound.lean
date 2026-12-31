import Tuza.UniformCases
import Tuza.ClaimClique

/-! # An unconditional comparison retaining the cost of each outstanding site -/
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

theorem uniform_estimate {z : ℝ}
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + z)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + z * X.claimPending.card := by
  simpa [mul_comm] using N.revision_estimate hb hm X hi hr (fun _ => z)
    (fun K P L i hu _ => H K P L i hu)

theorem compare_uniform {z : ℝ} (hz : 0 ≤ z)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + z)) :
    (160 + 2*z) * (coveringNumber G : ℝ) + (128 + 6*z) * (deficit (triangles G) : ℝ) +
      z * (supplement G (B ∪ O)).card + (X.sites.card : ℝ)/4 + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card ≤ (392 + 6*z) * (packingNumber G : ℝ) := by
  have hp := N.uniform_estimate hb hm X hi hr H
  have hq : 2 * coveringNumber G + (supplement G (B ∪ O)).card +
      X.claimPending.card + 6 * deficit (triangles G) ≤ 6 * packingNumber G := by
    have hm : X.claimPending.card ≤ singleCount (B ∪ O) :=
      (card_le_univ _).trans (by simp)
    have hs := singleCount_add (B ∪ O)
    have ha := N.preliminary.1
    have hle : (B ∪ O).card ≤ packingNumber G :=
      N.optimal.feasible.card_le_nu (triangles_triple G)
    rw [deficit_eq N.optimal]
    unfold packingNumber at *
    omega
  have hq' := (Nat.cast_le (α := ℝ)).mpr hq
  push_cast at hq'
  linarith only [hp,mul_le_mul_of_nonneg_left hq' hz]

include X in
theorem uniform_deficit :
    101 * coveringNumber G + 127 * deficit (triangles G) ≤ 259 * packingNumber G := by
  have H := N.compare_uniform hb hm X hi hr (z := 21) (by norm_num)
    (fun K P L i hu => by
      rw [show (86:ℝ) + 21 = 107 by norm_num]
      exact X.uniform_claim N.optimal hi K P _ _ hu)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H, Nat.cast_nonneg (α := ℝ) (supplement G (B ∪ O)).card,
    Nat.cast_nonneg (α := ℝ) X.sites.card, Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

end NormalBlocks

theorem bound259_deficit (G : SimpleGraph V) :
    101 * coveringNumber G + 127 * deficit (triangles G) ≤ 259 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.uniform_deficit hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound259 (G : SimpleGraph V) :
    101 * coveringNumber G ≤ 259 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound259_deficit G)

end
end Tuza


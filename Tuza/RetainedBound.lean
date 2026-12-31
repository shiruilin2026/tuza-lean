import Tuza.RetainedCost

/-! # An unconditional estimate with a separate saving at each open pair and reserve site -/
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

theorem compare_retained {z : ℝ} (hz : 0 ≤ z)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.residualSites,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + z)) :
    (160 + 2*z) * (coveringNumber G : ℝ) + (128 + 6*z) * (deficit (triangles G) : ℝ) +
      z * (supplement G (B ∪ O)).card + (X.sites.card : ℝ)/4 + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card + (z - 589/50) * ((X.openPairs.card : ℝ) + X.reserveSites.card) ≤
      (392 + 6*z) * (packingNumber G : ℝ) := by
  have hp := N.retained_cost hb hm X hi hr (fun _ => z) H
  rw [sum_const,nsmul_eq_mul] at hp
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) (X.retained_count N.optimal hi)
  push_cast at hc
  have hq : 2 * coveringNumber G + (supplement G (B ∪ O)).card +
      singleCount (B ∪ O) + 6 * deficit (triangles G) ≤ 6 * packingNumber G := by
    have hs := singleCount_add (B ∪ O)
    have ha := N.preliminary.1
    have hle : (B ∪ O).card ≤ packingNumber G :=
      N.optimal.feasible.card_le_nu (triangles_triple G)
    rw [deficit_eq N.optimal]
    unfold packingNumber at *
    omega
  have hq' := (Nat.cast_le (α := ℝ)).mpr hq
  push_cast at hq'
  linarith only [hp,mul_le_mul_of_nonneg_left hq' hz,congrArg (fun x => z*x) hc]


include X in
theorem retained_deficit_949 :
    375 * coveringNumber G + 421 * deficit (triangles G) ≤ 949 * packingNumber G := by
  have H := N.compare_retained hb hm X hi hr (z := 55/4) (by norm_num)
    (fun K P L i hu => by
      rw [show (86:ℝ) + 55/4 = 399/4 by norm_num]
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hu
      exact X.other_price N.optimal hi K P L (X.retained_sub hr) hn)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H, Nat.cast_nonneg (α := ℝ) (supplement G (B ∪ O)).card,
    Nat.cast_nonneg (α := ℝ) X.sites.card, Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card, Nat.cast_nonneg (α := ℝ) X.openPairs.card,
    Nat.cast_nonneg (α := ℝ) X.reserveSites.card]

end NormalBlocks

theorem bound949_deficit (G : SimpleGraph V) :
    375 * coveringNumber G + 421 * deficit (triangles G) ≤ 949 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.retained_deficit_949 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound949 (G : SimpleGraph V) :
    375 * coveringNumber G ≤ 949 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound949_deficit G)

end
end Tuza




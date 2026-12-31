import Tuza.FiveSum
import Tuza.RegularReserve

/-! # The fifth estimate when there is no separate sponsor -/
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

theorem five_only {α δ z : ℝ} (hδ : 0 ≤ δ) (hreg : 121/4*δ - 1/4 ≤ z) (ha : 0 ≤ α) (ha' : α + δ ≤ 1)
    (hz : 9/2 ≤ z) (hu : 187/32 - 307/32 * α - 2*δ ≤ z) (hc : 44 * α ≤ z)
    (hn : ¬∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + z * (X.reserveSites.card + X.claimPending.card + (C.release.card : ℝ)) := by
  let a := fun i => if i ∈ X.uSites then (187:ℝ)/32 else 9/2
  let b := fun i => if i ∈ X.uSites then (123:ℝ)/32 else 9/2
  let c := fun i => if i ∈ X.uSites then (-15:ℝ)/4 else 9/2
  have h₁ := N.sweep_fine_revision_estimate hb hm X hi hr a
    (fun i h => by norm_num [a,h]) (fun i _ h _ => by norm_num [a,h])
    (fun _ _ _ _ i ht hu' hx _ => False.elim (hn ⟨i,ht,hu',hx⟩))
  have h₅ := N.bare_estimate_flex hb hm X hi hr b
    (fun i h => by norm_num [b,h]) (fun i _ h _ => by norm_num [b,h])
    (fun _ _ _ _ i ht hu' hx _ => False.elim (hn ⟨i,ht,hu',hx⟩))
  have h₂ := N.fine_u_nosponsor hb hm X hi hr c
    (fun i h => by norm_num [c,h]) (fun i _ h => by norm_num [c,h]) hn
  have hsum : ∑ i ∈ X.claimPending, ((1-α-δ) * a i + δ * b i + α * c i) ≤
      ∑ _i ∈ X.claimPending, z := by
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ X.uSites
    · simp only [a,b,c,h,↓reduceIte]
      linarith only [hu]
    simp only [a,b,c,h,↓reduceIte]
    linarith only [hz]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at hsum
  have hv := (Nat.cast_le (α := ℝ)).mpr (card_le_card X.regular_reserve_sub)
  linarith only [hsum,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-α-δ by linarith only [ha']),
    mul_le_mul_of_nonneg_left h₅ hδ,
    mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) X.localProviders.card),
    mul_le_mul_of_nonneg_right hreg (Nat.cast_nonneg (α := ℝ) X.sites.card),
    mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) C.release.card),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ z by linarith only [hz])]

end NormalBlocks
end
end Tuza


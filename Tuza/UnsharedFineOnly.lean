import Tuza.UnsharedFineRefund

/-! # Using a giant site as the payer for all released bases -/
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

theorem fine_u_nosponsor (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 329/4 ≤ 86 + q i)
    (hd : ∀ i ∈ X.claimPending, i ∉ X.uSites → 181/2 ≤ 86 + q i)
    (hn : ¬∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 44 * C.release.card := by
  by_cases hh : X.uSites.Nonempty
  case neg =>
    exact (N.sweep_fine_revision_estimate hb hm X hi hr q
      (fun i hi' => False.elim (hh ⟨i,hi'⟩)) (fun i hi' hn' _ => hd i hi' hn')
      (fun _ _ _ _ i ht hu' hx _ => False.elim (hn ⟨i,ht,hu',hx⟩))).trans
        (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj⟩ := hh
  let E := releasedEdges C
  let q' i := q i + sharedCost E j i
  have hp := N.sweep_fine_refund_total hb hm X hi hr (X.revisedPrice q') (sharedSponsor E j)
    (fun _ _ _ _ _ _ _ H => H)
    (fun _ _ _ _ _ ht => ⟨j,X.u_inside hj,rfl,ht⟩)
    (by
      intro K P Z N' i hiu
      rw [revisedPrice,ite_eq_left (X.u_pending hiu),show q' i = q i + sharedCost E j i from rfl,
        ← add_assoc]
      exact X.collect_bundle N.optimal K P _ (released_blue_set N.optimal C) (X.u_inside hj)
        (X.released_bundle N.optimal hi K P Z N' hiu (hu i hiu)))
    (by
      intro i hut hiu _
      have hn' : i ≠ j := fun he => hiu (he.symm ▸ hj)
      rw [revisedPrice,ite_eq_left hut,show q' i = q i + sharedCost E j i from rfl,
        sharedCost,ite_eq_right hn',add_zero]
      exact ⟨fun _ _ _ _ _ H => hn' H.1,hd i hut hiu⟩)
    (by
      intro K P L N' i hut hiu hx
      have hn' : i ∉ X.claimPending := fun ht => hn ⟨i,ht,hiu,fun hu' => hx ⟨ht,hu'⟩⟩
      rw [revisedPrice,ite_eq_right hn']
      exact X.reserve_net_sub K P _ _ L N' (X.reserve_selected L N')
        (X.direct_net K P _ _ _ (X.claim_prices N.optimal hi P K L hut)
          (fun _ _ _ _ _ hm => hiu (hm.1.symm ▸ hj))))
  have hc := X.revision_cost N.optimal hi q'
  unfold q' at hc
  rw [X.shared_total q (X.u_pending hj)] at hc
  have ht := (Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)
  unfold E at hc
  linarith only [hp,hc,ht,Nat.cast_nonneg (α := ℝ) (X.givers \ X.outsiders X.paidSitesAll).card]

theorem fine_u_only {α z : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hz : 9/2 ≤ z) (hu : 187/32 - 307/32 * α ≤ z) (hc : 44 * α ≤ z)
    (hn : ¬∃ j ∈ X.claimPending, j ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry j)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + z * (X.reserveSites.card + X.claimPending.card + (C.release.card : ℝ)) := by
  let a := fun i => if i ∈ X.uSites then (187:ℝ)/32 else 9/2
  let c := fun i => if i ∈ X.uSites then (-15:ℝ)/4 else 9/2
  have h₁ := N.sweep_fine_revision_estimate hb hm X hi hr a
    (fun i h => by norm_num [a,h]) (fun i _ h _ => by norm_num [a,h])
    (fun _ _ _ _ i ht hu' hx _ => False.elim (hn ⟨i,ht,hu',hx⟩))
  have h₂ := N.fine_u_nosponsor hb hm X hi hr c
    (fun i h => by norm_num [c,h]) (fun i _ h => by norm_num [c,h]) hn
  have hsum : ∑ i ∈ X.claimPending, ((1-α) * a i + α * c i) ≤
      ∑ _i ∈ X.claimPending, z := by
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ X.uSites
    · simp only [a,c,h,↓reduceIte]
      linarith only [hu]
    simp only [a,c,h,↓reduceIte]
    linarith only [hz]
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha'),
    mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) C.release.card),
    mul_nonneg (show 0 ≤ z by linarith only [hz]) (Nat.cast_nonneg (α := ℝ) X.reserveSites.card)]

end NormalBlocks
end
end Tuza

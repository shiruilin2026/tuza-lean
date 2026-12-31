import Tuza.TailEstimate
import Tuza.TailRequest

/-! # A choice of three prices at each site for fixed global weights -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}




def ThreePrices (i : Fin (singleCount F)) (a b c : ℝ) :=
  ∀ K P (Z : C.KLabels X.shortMembers),
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i a ∧
    X.TailClaim K P X.paidSitesAll (X.selectedRule Z) i b ∧
    X.SharedClaim K P X.paidSitesAll (X.selectedRule Z) (releasedEdges C) i c

def Blend (i : Fin (singleCount F)) (α β z : ℝ) :=
  ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧ X.ThreePrices i a b c

theorem direct_three {z : ℝ} (H : ∀ K P (Z : C.KLabels X.shortMembers),
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i z) : X.ThreePrices i z z z :=
  fun K P Z => ⟨H K P Z,X.tail_mark K P _ _ (H K P Z) le_rfl,
    X.shared_mark K P _ _ (H K P Z) le_rfl⟩

theorem shared_three {a c : ℝ} (H : ∀ K P (Z : C.KLabels X.shortMembers),
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i a)
    (J : ∀ K P (Z : C.KLabels X.shortMembers),
      X.PartialBill K P X.paidSitesAll (X.selectedRule Z) i
        (fun _ T => ¬∃ f ∈ releasedEdges C, f ∈ T) c) :
    X.ThreePrices i a a c :=
  fun K P Z => ⟨H K P Z,X.tail_mark K P _ _ (H K P Z) le_rfl,
    X.shared_partial K P _ _ (J K P Z) le_rfl⟩

end
end Tuza.ColorPlan.RegularIndex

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

theorem blend_sum {α β : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1)
    (z : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ i ∈ X.claimPending, X.Blend i α β (z i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, z i) +
      β * (22 * X.reserveSites.card) + α * (58 * C.release.card) := by
  unfold Blend at H
  choose! a b c hp hq using H
  have h₁ := N.revision_estimate hb hm X hi hr (fun i => a i - 86) (by
    intro K P L i hu _
    rw [add_sub_cancel]
    exact (hq i hu K P L).1)
  have h₂ := N.tail_estimate hb hm X hi hr (fun i => b i - 86) (by
    intro K P L i hu
    rw [add_sub_cancel]
    exact (hq i hu K P L).2.1)
  have h₃ := N.collective_estimate hb hm X hi hr (released_blue_set N.optimal C)
    (fun i => c i - 86) (by
      intro K P L i hu
      rw [add_sub_cancel]
      exact (hq i hu K P L).2.2)
  have hv := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hv
  have hu := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-α-β by linarith only [hx])
  have ht := (Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)
  linarith only [hu,mul_le_mul_of_nonneg_left h₂ hb',mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left ht ha,hv]

theorem blend_compare {α β z : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1)
    (hA : α * 58 ≤ z) (hR : β * 22 ≤ z)
    (H : ∀ i ∈ X.claimPending, X.Blend i α β z) :
    (160 + 2*z) * (coveringNumber G : ℝ) + (128 + 6*z) * (deficit (triangles G) : ℝ) ≤
      (392 + 6*z) * (packingNumber G : ℝ) := by
  have hz : 0 ≤ z := le_trans (by positivity) hA
  have hw := N.blend_sum hb hm X hi hr ha hb' hx (fun _ => z) H
  rw [sum_const,nsmul_eq_mul] at hw
  have he := N.release_prelim hb hm hi
  rw [← X.reserve_count N.optimal hi] at he
  have he' := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at he'
  linarith only [hw,mul_le_mul_of_nonneg_left he' hz,
    mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) C.release.card),
    mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) X.reserveSites.card),
    Nat.cast_nonneg (α := ℝ) X.sites.card, Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

end NormalBlocks
end
end Tuza

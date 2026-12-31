import Tuza.SweepMixture
import Tuza.MultipleReserveCross

/-! # Charging only the sites which can dispense a contact -/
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




variable {z y : ℝ}

include h hi in
theorem collect_crossed_tail (hj : j ∈ X.outsiders D)
    (H : X.TailClaim K P D L i z) :
    X.NetClaim K P D L (X.dispContract j) i (z + X.crossedCharge j i) := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ X.dispBuy j i b σ c
  refine ⟨R,Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.crossedCharge j i := by
      have hu := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (A w s) (X.dispBuy j i)
      rw [expect_add_distrib,Fintype.expect_const] at hu
      have hv := (Rat.cast_le (K := ℝ)).mpr hu
      rw [Rat.cast_add] at hv
      unfold ClaimCost B
      linarith only [hv,X.crossed_cost h hi j i]
    have ht := expect_le_expect (s := univ) fun w _ => hs w
    conv_rhs at ht => rw [expect_add_distrib,Fintype.expect_const]
    linarith only [ht,hq]
  intro w
  constructor
  · intro b σ c s T hm hn hh
    exact X.disp_protects K hm hn (hh.mono_right subset_union_right)
  intro b σ c s T e k I hd hn hh
  exact (hA w b σ c s T e k I hd hn (hh.mono_right subset_union_left)).imp_left
    (fun ht => ⟨j,hj,rfl,ht⟩)
variable (q' : Fin (singleCount F) → ℝ)

theorem crossed_tail_total (hj : j ∈ X.claimPending) :
    (∑ i ∈ X.claimPending, (q' i + X.crossedCharge j i)) =
      (∑ i ∈ X.claimPending, q' i) + 22 * X.crossedReserve.card := by
  rw [sum_add_distrib]
  simp [crossedCharge,hj]

include h hi

theorem crossed_sweep_tail (Z : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers Z.red Z.spoke)
    (hj : j ∈ X.claimPending) (hj' : j ∉ X.uSites)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q' i)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.TailClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q' i)) :
    X.SweepJoint P K X.paidSitesAll (X.uSelected Z M)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (fun i => q' i + X.crossedCharge j i) i) := by
  apply X.sweep_u_joint h hi K P (X.dispContract j) Z M _ (fun _ _ _ _ _ _ _ H => H)
  · intro i hi'
    have hn : i ≠ j := fun he => hj' (he ▸ hi')
    rw [revisedPrice,ite_eq_left (X.u_pending hi'),crossedCharge,ite_eq_right hn,add_zero]
    exact ⟨fun _ _ _ _ _ H => hn H.1,hu i hi'⟩
  intro i hut hiu
  rw [revisedPrice]
  split
  · rename_i hi'
    rw [← add_assoc]
    exact X.collect_crossed_tail h hi K P _ _
      (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hj))) (H i hi' hiu)
  rename_i hn
  exact X.direct_net K P _ _ _ (X.claim_prices h hi P K Z hut)
    (fun _ _ _ _ _ hm => hn (hm.1.symm ▸ hj))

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

theorem crossed_sweep_tail_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 371/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.TailClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 22 * X.crossedReserve.card := by
  by_cases hh : ∃ j ∈ X.claimPending, j ∉ X.uSites
  case neg =>
    exact (N.sweep_u_revision_estimate hb hm X hi hr q hu
      (fun _ _ _ i hj hn => False.elim (hh ⟨i,hj,hn⟩))).trans
        (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj,hn⟩ := hh
  have hp := N.sweep_u_total hb hm X hi hr (X.revisedPrice (fun i => q i + X.crossedCharge j i))
    (fun K P L M => X.crossed_sweep_tail N.optimal hi K P q L M hj hn hu (H K P L))
  have hc := X.revision_cost N.optimal hi (fun i => q i + X.crossedCharge j i)
  rw [X.crossed_tail_total q hj] at hc
  linarith only [hp,hc]
theorem crossed_sweep_sum {α β : ℝ} (ha : 0 ≤ α) (hb' : 0 ≤ β) (hx : α + β ≤ 1)
    (z : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ i ∈ X.claimPending, X.SweepBlend i α β (z i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, z i) +
      β * (22 * X.crossedReserve.card) + α * (58 * C.release.card) := by
  unfold SweepBlend at H
  choose! a b c hp hs hq hc using H
  have h₁ := N.sweep_u_revision_estimate hb hm X hi hr (fun i => a i - 86) (by
    intro i hu
    rw [add_sub_cancel]
    exact (hs i (X.u_pending hu) hu).1) (by
    intro K P L i hu hn _
    rw [add_sub_cancel]
    exact (hq i hu hn K P L).1)
  have h₂ := N.crossed_sweep_tail_estimate hb hm X hi hr (fun i => b i - 86) (by
    intro i hu
    rw [add_sub_cancel]
    exact (hs i (X.u_pending hu) hu).2) (by
    intro K P L i hu hn
    rw [add_sub_cancel]
    exact (hq i hu hn K P L).2.1)
  have h₃ := N.collective_estimate hb hm X hi hr (released_blue_set N.optimal C)
    (fun i => c i - 86) (by
      intro K P L i hu
      rw [add_sub_cancel]
      exact hc i hu K P L)
  have hv := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hv
  have hu := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-α-β by linarith only [hx])
  have ht := (Nat.cast_le (α := ℝ)).mpr (released_card N.optimal C)
  linarith only [hu,mul_le_mul_of_nonneg_left h₂ hb',mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left ht ha,hv]

end NormalBlocks
end
end Tuza

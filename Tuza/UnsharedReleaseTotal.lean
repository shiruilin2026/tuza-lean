import Tuza.UnsharedReleaseBundle

/-! # Synchronized purchases when the released bases are bought once -/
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

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

variable {E : Edges V}
include h

theorem collect_bundle (he : E ⊆ C.blue) (hj : j ∈ X.outsiders X.paidSitesAll)
    (H : X.SweepBundle K P L E i z) :
    X.SweepClaim K P X.paidSitesAll L (sharedSponsor E j) i (z + sharedCost E j i) := by
  obtain ⟨Q,A,hq,hA⟩ := H
  let R := TicketSite.nil C (X.entry_single i)
  let B (v : CoinSet F) (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A v w b s c ∪ sharedBuyer E j i b σ c
  refine ⟨R,fun v _ => Q v,B,?_,?_,fun t => False.elim (notMem_empty _ t.property)⟩
  · have hs (v) (w) : X.ClaimCost P (fun _ => Q v) (B v) w ≤ X.totalOrders P (Q v) +
        (↑(Tuza.Requests.bill (A v w)) : ℝ) + sharedCost E j i := by
      have hu := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (fun b _ c => A v w b s c) (sharedBuyer E j i)
      rw [expect_add_distrib,Fintype.expect_const,mark_splits] at hu
      have hv := (Rat.cast_le (K := ℝ)).mpr hu
      rw [Rat.cast_add] at hv
      unfold ClaimCost B
      linarith only [hv,shared_bill h he j i]
    have ht := expect_le_expect (s := univ) fun v _ =>
      expect_le_expect (s := univ) fun w _ => hs v w
    conv_rhs at ht => simp only [expect_add_distrib,Fintype.expect_const]
    have hv := (Rat.cast_le (K := ℝ)).mpr R.net_le
    rw [show R.fee = 0 from TicketSite.nil_fee ..,Rat.cast_zero] at hv
    rw [expect_add_distrib] at hq
    have hh : (𝔼 v, 𝔼 w, (↑(Tuza.Requests.bill (A v w)) : ℝ)) =
        𝔼 v, (↑(𝔼 w, Tuza.Requests.bill (A v w)) : ℝ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [hh] at ht
    linarith only [ht,hq,hv]
  intro v w
  constructor
  · intro b σ c s T hm hn hh
    obtain ⟨rfl,ht⟩ := hm
    have h₀ := hh.mono_right subset_union_right
    rw [sharedBuyer,ite_eq_left rfl] at h₀
    exact shared_hits K he ht hn h₀
  intro b σ c s T e k I hd hn hh
  rcases hA v w b σ c s T e k I hd hn (hh.mono_right subset_union_left) with ht|ht
  · exact .inl ⟨j,hj,rfl,ht⟩
  exact .inr (.inr (.inr ht))

include hi

variable (q' : Fin (singleCount F) → ℝ)

theorem sweep_u_shared (Z : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers Z.red Z.spoke)
    (hj : j ∈ X.claimPending)
    (hu : ∀ i ∈ X.uSites, 329/4 ≤ 86 + q' i)
    (H : ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.SharedClaim K P X.paidSitesAll (X.selectedRule Z) (releasedEdges C) i (86 + q' i)) :
    X.SweepJoint P K X.paidSitesAll (X.uSelected Z M)
      (∑ i ∈ X.outsiders X.paidSitesAll,
        X.revisedPrice (fun i => q' i + sharedCost (releasedEdges C) j i) i) := by
  have he := released_blue_set h C
  have hj' := X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hj))
  apply X.contracts_sweep P K _ _ (sharedSponsor (releasedEdges C) j)
    (X.revisedPrice (fun i => q' i + sharedCost (releasedEdges C) j i))
  intro i hut
  rw [revisedPrice]
  split
  · rename_i hi'
    rw [← add_assoc]
    by_cases hU : i ∈ X.uSites
    · exact X.collect_bundle h K P _ he hj' (X.released_bundle h hi K P Z M hU (hu i hU))
    exact X.sweep_u_sub K P _ Z M (X.sweep_outside h K P _ _ _ hU (fun _ _ _ _ _ _ _ h => h)
      (X.collect_shared h K P _ _ he hj' (H i hi' hU)))
  rename_i hn
  have hU : i ∉ X.uSites := fun hu => hn (X.u_pending hu)
  exact X.sweep_u_sub K P _ Z M (X.sweep_outside h K P _ _ _ hU (fun _ _ _ _ _ _ _ h => h)
    (X.direct_net K P _ _ _ (X.claim_prices h hi P K Z hut)
      (fun _ _ _ _ _ hm => hn (hm.1.symm ▸ hj))))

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

theorem sweep_u_collective_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (hu : ∀ i ∈ X.uSites, 329/4 ≤ 86 + q i)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending, i ∉ X.uSites →
      X.SharedClaim K P X.paidSitesAll (X.selectedRule L) (releasedEdges C) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card ≤
      392 * (packingNumber G : ℝ) + (∑ i ∈ X.claimPending, q i) + 58 * (releasedEdges C).card := by
  by_cases hh : X.claimPending.Nonempty
  case neg =>
    exact (N.revision_estimate hb hm X hi hr q
      (fun _ _ _ i hu => False.elim (hh ⟨i,hu⟩))).trans
        (le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj⟩ := hh
  have hp := N.sweep_u_total hb hm X hi hr (X.revisedPrice
    (fun i => q i + sharedCost (releasedEdges C) j i))
    (fun K P L M => X.sweep_u_shared N.optimal hi K P q L M hj hu (H K P L))
  have hc := X.revision_cost N.optimal hi (fun i => q i + sharedCost (releasedEdges C) j i)
  rw [X.shared_total q hj] at hc
  linarith only [hp,hc]

end NormalBlocks
end
end Tuza

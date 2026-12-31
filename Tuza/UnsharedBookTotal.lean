import Tuza.UnsharedBooks

/-! # Charging a family of shared partners once in the global inequality -/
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


variable {A : SiteSet F} {E : Edges V} (q : Fin (singleCount F) → ℝ)

def sharedDebit (E : Edges V) (A : SiteSet F) (j : Fin (singleCount F))
    (q : Fin (singleCount F) → ℝ) (i : Fin (singleCount F)) :=
  if i ∈ A then -28 + sharedCost E j i else q i

theorem shared_sum (ha : A ⊆ X.claimPending) (hj : j ∈ A) (E : Edges V) :
    (∑ i ∈ X.claimPending, sharedDebit E A j q i) =
      58 * (E.card : ℝ) - 28 * A.card + ∑ i ∈ X.claimPending \ A, q i := by
  rw [← sum_sdiff ha]
  have he : ∀ i ∈ X.claimPending \ A, sharedDebit E A j q i = q i :=
    fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  have hf : ∀ i ∈ A, sharedDebit E A j q i = -28 + sharedCost E j i :=
    fun i hi => ite_eq_left hi
  have hc : (∑ i ∈ A, sharedCost E j i) = 58 * (E.card : ℝ) := by
    simp [sharedCost,hj]
  rw [sum_congr rfl he,sum_congr rfl hf,sum_add_distrib,hc,sum_const,nsmul_eq_mul]
  ring

include h hi

theorem shared_prices (Z : C.KLabels X.shortMembers) (he : E ⊆ C.blue)
    (ha : A ⊆ X.claimPending) (hj : j ∈ A) (hu : ∀ i ∈ A, X.bookOnly E i)
    (hp : ∀ i ∈ X.claimPending \ A,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q i)) :
    X.NetJoint P K X.paidSitesAll (X.selectedRule Z)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (sharedDebit E A j q) i) := by
  apply X.contracts_net_joint P K X.paidSitesAll (X.selectedRule Z)
    (sharedSponsor E j) (X.revisedPrice (sharedDebit E A j q))
  intro i hut
  by_cases hi' : i ∈ A
  · rw [revisedPrice,ite_eq_left (ha hi'),sharedDebit,ite_eq_left hi',
      ←add_assoc,show (86:ℝ) + -28 = 58 by norm_num]
    exact X.book_funded h K P _ _ he
      (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub (ha hj)))) (hu i hi')
  apply X.contract_net
  refine X.contract_free K P _ _ _ ?_ (fun _ _ _ _ _ hh => hi' (hh.1.symm ▸ hj))
  rw [revisedPrice]
  split
  · rename_i hI
    rw [sharedDebit,ite_eq_right hi']
    exact hp i (mem_sdiff.mpr ⟨hI,hi'⟩)
  exact X.claim_prices h hi P K Z hut

omit hi in
theorem u_books :
    ∀ i ∈ X.uSites, X.bookOnly (blueBooks C) i := by
  intro i hu
  obtain ⟨_,_,H⟩ := mem_filter.mp hu
  exact X.giant_books h H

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

theorem book_shared_estimate {A : SiteSet (B ∪ O)} (ha : A ⊆ X.claimPending) (he : E ⊆ C.blue)
    (hu : ∀ i ∈ A, X.bookOnly E i) (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ A,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + 28*A.card ≤
      392 * (packingNumber G : ℝ) + 58*E.card + ∑ i ∈ X.claimPending \ A, q i := by
  by_cases he' : A.Nonempty
  · obtain ⟨j,hj⟩ := he'
    have hh := N.net_total hb hm X hi hr (X.revisedPrice (sharedDebit E A j q))
      (fun K P L => X.shared_prices N.optimal hi K P q L he ha hj hu (H K P L))
    have hp := X.revision_cost N.optimal hi (sharedDebit E A j q)
    rw [X.shared_sum q ha hj E] at hp
    linarith only [hh,hp]
  have hm' : X.PairedTerms A (fun _ _ _ _ _ _ => False) :=
    fun i hi => False.elim (he' ⟨i,hi⟩)
  have hh := N.pair_estimate hb hm X hi hr ha hm' q H
  rw [not_nonempty_iff_eq_empty.mp he',card_empty] at hh ⊢
  push_cast at hh ⊢
  linarith only [hh,Nat.cast_nonneg (α := ℝ) E.card]

theorem shared_u_estimate (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ X.uSites,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + 28*X.uSites.card ≤
      392 * (packingNumber G : ℝ) + 290*(books O).card + ∑ i ∈ X.claimPending \ X.uSites, q i := by
  have hh := N.book_shared_estimate hb hm X hi hr (A := X.uSites) (filter_subset _ _)
    (show blueBooks C ⊆ C.blue from inter_subset_right) (X.u_books N.optimal) q H
  have hp := (Nat.cast_le (α := ℝ)).mpr (blue_books_bound N.optimal C)
  rw [hb,N.ordinary_eq] at hp
  push_cast at hp
  linarith only [hh,hp]

end NormalBlocks
end
end Tuza

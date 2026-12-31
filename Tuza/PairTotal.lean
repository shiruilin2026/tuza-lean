import Tuza.PairMatching

/-! # Removing paired short requests from the residual sum -/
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


variable {B : SiteSet F} {M : Contract C}

theorem paired_restrict (hm : X.PairedTerms B M) :
    X.PairedTerms B (fun i w s b c T => i ∈ B ∧ M i w s b c T) := by
  intro i hi
  obtain ⟨j,hj,hn,T,H,J,u,A,h₁,h₂⟩ := hm i hi
  exact ⟨j,hj,hn,T,H,J,u,A,fun w s b c U => by simp [hi,h₁ w s b c U],
    fun w s b c U => by simp [hj,h₂ w s b c U]⟩

def pairedDebit (B : SiteSet F) (q : Fin (singleCount F) → ℝ) (i : Fin (singleCount F)) :=
  if i ∈ B then -(1:ℝ)/8 else q i

theorem paired_sum (hb : B ⊆ X.claimPending) (q : Fin (singleCount F) → ℝ) :
    (∑ i ∈ X.claimPending, pairedDebit B q i) =
      (∑ i ∈ X.claimPending \ B, q i) - (B.card : ℝ)/8 := by
  rw [← sum_sdiff hb]
  have he : ∀ i ∈ X.claimPending \ B, pairedDebit B q i = q i :=
    fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  have hf : ∀ i ∈ B, pairedDebit B q i = -1/8 := fun i hi => ite_eq_left hi
  rw [sum_congr rfl he,sum_congr rfl hf,sum_const,nsmul_eq_mul]
  ring

include h hi

set_option maxHeartbeats 600000 in
theorem pair_prices (hb : B ⊆ X.claimPending) (hm : X.PairedTerms B M)
    (Z : C.KLabels X.shortMembers) (q : Fin (singleCount F) → ℝ)
    (hp : ∀ i ∈ X.claimPending \ B,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (86 + q i)) :
    X.NetJoint P K X.paidSitesAll (X.selectedRule Z)
      (∑ i ∈ X.outsiders X.paidSitesAll, X.revisedPrice (pairedDebit B q) i) := by
  let M' : Contract C := fun i w s b c T => i ∈ B ∧ M i w s b c T
  apply X.contracts_net_joint P K X.paidSitesAll (X.selectedRule Z) M' (X.revisedPrice (pairedDebit B q))
  intro i hut
  by_cases hi' : i ∈ B
  · rw [revisedPrice,ite_eq_left (hb hi'),pairedDebit,ite_eq_left hi',show (86:ℝ) + -1/8 = 687/8 by norm_num]
    exact X.paired_net h K P _ _
      (hb.trans (X.claim_pending_sub.trans (X.page_pending_sub.trans X.pending_smaller)))
      (X.paired_restrict hm) hi'
  apply X.contract_net
  refine X.contract_free K P _ _ M' ?_ (fun _ _ _ _ _ hh => hi' hh.1)
  rw [revisedPrice]
  split
  · rename_i hu
    rw [pairedDebit,ite_eq_right hi']
    exact hp i (mem_sdiff.mpr ⟨hu,hi'⟩)
  exact X.claim_prices h hi P K Z hut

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

theorem pair_estimate {A : SiteSet (B ∪ O)} (ha : A ⊆ X.claimPending)
    {M : Contract C} (hm' : X.PairedTerms A M)
    (q : Fin (singleCount (B ∪ O)) → ℝ)
    (H : ∀ K P (L : C.KLabels X.shortMembers), ∀ i ∈ X.claimPending \ A,
      X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (86 + q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + (A.card : ℝ)/8 ≤
      392 * (packingNumber G : ℝ) + ∑ i ∈ X.claimPending \ A, q i := by
  have hb' := N.net_total hb hm X hi hr (X.revisedPrice (pairedDebit A q))
    (fun K P L => X.pair_prices N.optimal hi K P ha hm' L q (H K P L))
  have hp := X.revision_cost N.optimal hi (pairedDebit A q)
  rw [X.paired_sum ha q] at hp
  linarith only [hb',hp]

theorem pair_reduction :
    ∃ A ⊆ X.claimPending, X.NoCommonRequest (X.claimPending \ A) ∧
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + 6 * X.moveSites.card + 3/2 * X.fanMembers.card + (A.card : ℝ)/8 ≤
      392 * (packingNumber G : ℝ) + 31/2 * (X.claimPending \ A).card := by
  obtain ⟨A,hA,hn,M,hM⟩ := X.choose_pairs N.optimal X.claimPending
  refine ⟨A,hA,hn,?_⟩
  have hp := N.pair_estimate hb hm X hi hr hA hM (fun _ => 31/2)
    (fun K P L i hu => by
      rw [show (86:ℝ) + 31/2 = 203/2 by norm_num]
      exact X.selected_fallback N.optimal hi K P L (mem_sdiff.mp hu).1)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (31/2 : ℝ)] at hp
  exact hp

end NormalBlocks
end
end Tuza
